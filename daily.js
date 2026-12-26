(()=>{// Rockpool Sudoku rules and solver.
// A level is {n, g: given string ('.' empty), p: pool string ('1' pool, '0' sand), s: solution}.
// Partners add up to n+1. At high tide each number in a pool turns into its partner, and the grid must still be a sudoku.
// The same thing said another way: in every row, column and box, partners are both in pools or both on sand.
const Eng=(()=>{
 const shapes={4:[2,2],6:[3,2],9:[3,3]},cache={};
 const bits=m=>{let c=0;while(m){m&=m-1;c++}return c},low=m=>31-Math.clz32(m&-m);
 function geo(n){if(cache[n])return cache[n];const[bw,bh]=shapes[n],U=[];
  for(let r=0;r<n;r++)U.push({k:'row',i:r,c:[...Array(n)].map((_,c)=>r*n+c)});
  for(let c=0;c<n;c++)U.push({k:'column',i:c,c:[...Array(n)].map((_,r)=>r*n+c)});
  for(let b=0;b<n;b++){const R=Math.floor(b/(n/bw))*bh,C=b%(n/bw)*bw;U.push({k:'box',i:b,c:[...Array(n)].map((_,q)=>(R+Math.floor(q/bw))*n+C+q%bw)})}
  const of=[...Array(n*n)].map((_,i)=>U.filter(u=>u.c.includes(i))),peers=of.map((us,i)=>[...new Set(us.flatMap(u=>u.c))].filter(x=>x!==i));
  return cache[n]={n,bw,bh,U,of,peers,all:(1<<n)-1}}
 const flip=(v,n)=>v?n+1-v:0,atHigh=(v,w,n)=>w?flip(v,n):v;
 // squares that clash: {low:Set, high:Set}
 function clashes(b,p,n){const o={low:new Set,high:new Set,unit:{}};for(const u of geo(n).U)for(const t of ['low','high']){const s={};for(const c of u.c){const v=t==='low'?b[c]:atHigh(b[c],p[c],n);if(v)(s[v]=s[v]||[]).push(c)}for(const v in s)if(s[v].length>1){s[v].forEach(c=>o[t].add(c));o.unit[t]=o.unit[t]||{u,v:+v}}}return o}
 const won=(b,p,n)=>{if(b.some(v=>!v))return false;const c=clashes(b,p,n);return!c.low.size&&!c.high.size};
 // candidates from placed numbers. tide=false gives ordinary sudoku.
 function cands(b,p,n,tide=true){const G=geo(n),K=b.map((v,i)=>{if(v)return 0;let m=G.all;for(const q of G.peers[i])if(b[q])m&=~(1<<b[q]-1);return m});
  if(tide)for(const u of G.U){const mid=n%2?(n+1)/2:0;if(mid){const odd=u.c.filter(c=>p[c]).length%2;for(const c of u.c)if(p[c]!=odd)K[c]&=~(1<<mid-1)}
   for(const c of u.c)if(b[c]){const q=flip(b[c],n);if(q!==b[c])for(const d of u.c)if(p[d]!==p[c])K[d]&=~(1<<q-1)}}
  return K}
 // one round of harder eliminations; returns the name of the first kind that removed anything
 function harder(K,b,p,n){const G=geo(n);let hit=false;
  for(const u of G.U)for(const c of u.c)if(K[c])for(let m=K[c];m;m&=m-1){const v=low(m)+1,q=flip(v,n);if(q===v)continue;if(!u.c.some(d=>d!==c&&p[d]===p[c]&&(b[d]===q||K[d]>>q-1&1))){K[c]&=~(1<<v-1);hit=true}}
  if(hit)return'partner';
  for(const u of G.U)for(let v=0;v<n;v++){const w=u.c.filter(c=>K[c]>>v&1);if(w.length<2||w.length>n/2)continue;for(const x of G.U)if(x!==u&&w.every(c=>x.c.includes(c)))for(const c of x.c)if(!w.includes(c)&&K[c]>>v&1){K[c]&=~(1<<v);hit=true}}
  if(hit)return'locked';
  for(const u of G.U){const e=u.c.filter(c=>K[c]);
   for(let i=0;i<e.length;i++)for(let j=i+1;j<e.length;j++){const m=K[e[i]]|K[e[j]];if(bits(m)===2)for(const c of e)if(c!==e[i]&&c!==e[j]&&K[c]&m){K[c]&=~m;hit=true}}
   for(let v=0;v<n;v++)for(let w=v+1;w<n;w++){const m=1<<v|1<<w,A=e.filter(c=>K[c]>>v&1),B=e.filter(c=>K[c]>>w&1);if(A.length===2&&B.length===2&&A[0]===B[0]&&A[1]===B[1])for(const c of A)if(K[c]&~m){K[c]&=m;hit=true}}}
  return hit?'pairs':null}
 // every placement that follows at once from the candidates
 function singles(K,b,n){const G=geo(n),o=new Map();for(const u of G.U)for(let v=0;v<n;v++){if(u.c.some(c=>b[c]===v+1))continue;const w=u.c.filter(c=>K[c]>>v&1);if(w.length===1&&!o.has(w[0]))o.set(w[0],{c:w[0],v:v+1,how:'only',u})}
  K.forEach((m,c)=>{if(m&&bits(m)===1&&!o.has(c))o.set(c,{c,v:low(m)+1,how:'last'})});return[...o.values()]}
 // next step a person could find. lvl 0 ordinary sudoku, 1 tide rule, then one more per harder round
 function step(b,p,n,cap=99){let K=cands(b,p,n,false),s=singles(K,b,n);if(s.length)return{lvl:0,used:[],s};
  K=cands(b,p,n);s=singles(K,b,n);if(s.length)return{lvl:1,used:[],s};
  const used=[];while(used.length<cap){const h=harder(K,b,p,n);if(!h)return null;used.push(h);if(b.some((v,i)=>!v&&!K[i]))return null;s=singles(K,b,n);if(s.length)return{lvl:1+used.length,used,s}}return null}
 const W={partner:4,locked:5,pairs:8};
 // plays the whole level by logic. score rises with harder steps and with fewer places to look
 function grade(g,p,n,cap=99){const b=g.slice(),log=[0,0,0];let score=0,peak=0;while(true){const e=b.filter(v=>!v).length;if(!e)break;const r=step(b,p,n,cap);if(!r)return null;const cost=(r.lvl?2.5:1)+r.used.reduce((a,x)=>a+W[x],0);peak=Math.max(peak,cost);log[Math.min(r.lvl,2)]++;score+=cost+Math.log2(e/r.s.length)*.6;const q=r.s[0];b[q.c]=q.v}
  return{score:Math.round(score*10)/10,peak,ordinary:log[0],tide:log[1],hard:log[2],end:b}}
 // number of answers, up to lim
 function count(g,p,n,tide=true,lim=2){let k=0;const b=g.slice();(function f(){if(k>=lim)return;const K=cands(b,p,n,tide);let best=-1,bc=99;for(let i=0;i<b.length;i++)if(!b[i]){const c=bits(K[i]);if(c<bc){bc=c;best=i;if(c<2)break}}if(best<0){k++;return}for(let m=K[best];m;m&=m-1){b[best]=low(m)+1;f();b[best]=0;if(k>=lim)return}})();return k}
 return{geo,flip,atHigh,clashes,won,cands,step,grade,count,bits,low}})();


// Daily boards, Monday first: size, clues (a letter is a run of empty squares), pools in hex
const DAILY=`6 126e5a1c21a33a1e32a42e 1800c6b6e
6 b6b2i3e26a3b62b6c3 5cf02dd40
9 13f84689b7a35a28c4a3d9a81a851d7e7c29a6c1c64a38a2c29a37a 0601614200180d4ce2638
9 b6c9a5b81c743b4b8e64g2a1e1d46a1a96b8e7e83512c 1d75c20081aebc9274570
9 d398a738a2f97c35c8a5a1o6a2b8d5f3d14d2a3a 4aed8ca1f2e4380112048
9 1a78b6za9b3f2d4c3f18d6f1b5d 5001596475ab85a76f998
9 c3q4e6i4a1e2i1b9a2d3b214j e67e655b44c539e09ced0
6 c4a1c2a6a3a16a416b33b6a2c34a 0005f9d98
6 g5a2i1d1a35a2b2a31 e9401bd40
9 b5f47a6b251b9a4b73b4a1a3a2b78c166a14a97c5c4b774a153a6f7c 8403a0e001c0036e34920
9 b263a1g8a52a76c4c9d8b4c9c33a8d9a2a4b97a5c74b2a7g6 f6c8a3000043a25487000
9 a7c59c1a2a97e3c4f157e7a8d759a4a6b5f9a8b4a5e5d 84dda83b75461582ef220
9 a5b3c4b3d1i8a7c5b251a3d7a38e67d8b3h1f86a 3c5bcec44c8091f449a18
9 8a4l4e5n6a13c2i159f4k2a9d 765322c032a164b21f338
6 b1b263a541e6b6a2a2c3a36b1a 84ca00a2d
6 c2i6f5f6a363b2a 93a914c1e
9 6b21c9b58a4a2b2193a6b2c7c51a3a9a8a6j1j42a57a45738b92 a627221f860642c370bc8
9 d1f4b37a539j35f614c29b7c6a16c5a3f7d839a1c 8d3c552af287e76be54a8
9 7b4c1a1a48d6a5b3b87b1p4a6c292e7b4132c6e4b9a dc42241ea9d3a1e5de7c0
9 b3k7b52e6b4f9i6c9c3b8i2g5a2c6a a200533b1f858a81afa48
9 d3z7j87a43e6b6b1c9c3d6g8a 642a3048432363c050600
6 4c2e451a2a34a3e4a61e53 01ecc002d
6 a321j3e6j2b4a 27a02d5c9
9 a26e9a145b38a7831496a5d615a4a4c3a1819a4a5m59a3e6b5a8b c465d0520c2f7883a0cf8
9 f7c4a6f6791a3d9b6a3a3a6g1b2c91b8b9a3d3b51d5a8b 10be767803acb0c1f4138
9 b6a3b7a8b4a5b9h473b2d2d7d8f7f2a6a5b9a7h45a 946358666a3e3f471f8f0
9 4e2h97a9a3b2f9b7m2j4b9f9b439b6d 90b8070fa0e5bc1600020
9 5a7q2d4f64o7a51a2l1b3h94 114422ec1da45de201250
6 b2b4c21c14c3b2a24315a1a63b 30c198606
6 i36b3a62h52f2b 00344987a
9 3b5c7b8a713a467b684m46b2c92a1a8b5d9c2a73b6a14c84b5a 161fcd42400053740fcd0
9 39a8b567c5b8d846c2a8a19a4d96c8d23d9b7d84b3d982d7b 462200db00010c4865fa0
9 a27b9b3h969d8c7294b6a9a3c74e7d2c1f8f7a4b5c 001a58553c571bed703f8
9 a7a9c5d2b9a8b8p1i9b3b6c4293a5a2f75a3f 3c695aa284a9808b69300
9 d9b21f4h9b4m71b5i4d8b8a3o 22073c2846816563da730
6 b1e512d2b3b65b54c6a3b5 25460530c
6 a3a1j2b3f163d2c1 7ae033003
9 218b367e2a185a56a18a39a3a19e8b6b4j8a167c2f85b258b41a 5d7b166bc3be294090000
9 d9a157d5j9b7a4e2a935726f49b8a8b2a7a99a2b5c4e8b 9eaa6f919ac6c73050e80
9 a7f69n128a8i28e7h34b2c182c7g842a7 6b0393803098706a5d3b8
9 c1b65b1f9k1l2d27a1c645e3d7e2c4c 6141840f6bf8880a04b40
9 t9d2b9o262c51h2i567h 2a250c27935ab7ba433f8
6 6d33a2a46d155c3e61a63c 462c33c00
6 b3a51e44g2d6a5b1e 03302e01d
9 9c51a433i51c62f8a646c24c4a3b978c82b5i98b6875431 3b30b7c631219dde45bb0
9 9f3a5a2f36b412a5a8b5b7b51c34a4d7a28b97k9a2g6a b4f8850153c793c1e60c0
9 9f82643a28e8a9f6i9d6c67a89b61f4a5b96c3g 88603a103ec4453944020
9 a6c8a2l4a3f9a7g6c7a67c1e8o4c2d c89c4cfca004c80a04b80
9 c2e3b8e6b31r3f9b8f79a63f5c6d7b a057c24c0084000dc6908
6 a2b3a3c622b613b325h365b 479c00a30
6 l14b2a2e4b35e41 01b44f005
9 7915d62a8c9c64d5c6f51a8a6a3b3a4a58b8a5a49613b36a82b649b1a8a 8b02bb75c01814c21cdb8
9 e69d65i72c4c63f8a1a4f72a1a9a7c34a4a6e76a91a85a 6019ce2eb72f744e17a28
9 a6c2b9b1a4c2273e64b27i1b3q1a1a32b84b2a1b6a 8d52bf4d2a5c64a4523c8
9 b8f3d1d6e8f9c5c4c26e9b9f7c6g5a1a3c e77d79786785a3e95a810
9 816d9p5b5s8o7a2b5a4b81a4a7b 9469105a65cd5aebf2f88
6 a3c66a1a32a15c364a51b6a2f5 53a0c0b40
6 b5f5f3b5a2f5151c3 d9b000c1d
9 6j4c2a81a95b674a4c953196e8a35d9e246a592a58b4c8d12a ac15791e0f9f62fd60e10
9 b85b7c4a32l1f3a2a928d5a16f5b6b1a7a794c3b61c5b 1c1d8d42800000315cb30
9 h3d9a8a6d6b5f3c5a487c9b7f17a639b8b6c9a2e5a7a 7bd7a5380115c80880000
9 b3c9h3c1a6d7d8b71j4i1c8h16a3b9d5 655a404046011929a3650
9 d6a9a2a5c2i3g6c6f1c5k1a8r7 4248312d893ca7dffb678
6 4b2c5c452e3b4d15a16d 1401453ca
6 b3c1g2d1a2c5a3c3c6 1860c3145
9 b29c3b617a28a4c8b21a8b193d5a2a7b1194a8a72b73h9b8a42a48f 7c508b1b12878050e0ac0
9 a1f37e9c3a759a188b3e1456a8b9a9c1b22g4c2a4b5d8c7 0042bea28005153159640
9 e2e8b6c96k746b4a63e8a12a9b331f4e87k 7701df771fac8c219e000
9 e31a2d9c3a3d5e6a2a1g26e1b5f4j7a2f3a f42e351b0b85c39adf7d0
9 k12a7a49e4k43f9g3f8d8q 691172bc1d8b438af7328
6 2e1c2a4b2a15a2c34156f3 317b80d40
6 31o4a5b1a5a1i d9e000775
9 c62a19a8d43d63a8452f643a9b6328e42a7c24e13a98c6b82b5b f76aacdbe142175361858
9 3798c6c4g2e9g945d8a7b1a5a7b28e7b6b7b8b9c4e d67034bd1bf2402108298
9 c4a912d6a3a84d52b3d2a5b4a53b2c1b95a4c69m9i 7168d04110bd2d0703420
9 j2l7a3e3a1b5c4g7d48g9a7e4a2c94a5a e14201f02804271826a60
9 c6l3h8a2j342c7c9g1e9b62c7g3b 0049d5872002eb39525f8
6 1a2b3435a6b56a4c1a3c3b4e6 14624c24f
6 c5c54e2b6k5a2c4 0287ad6c0
9 a92457a6c49f7b864f4a35c83b1a9h8421b9b78b6g78b53a 080c7662492ad04086180
9 a6a37c473a948651a8h1a7i2f65b1b6a7c41a39b6c5b8c7a6 8268e2c00bbe7497090f0
9 c6b8a3c52a4a6b1c2a5d3h57e594d7d5h9d983c21 3c3f642ae20e62fd988c0
9 f7f6e7b14c3d62h3e1c86m7d72e93 6024210ab6cb80016a7f0
9 a1d7l4o6c972c3b14c9g2a6c8l8 c9f6c84000050b84c4208
6 b5a2a124c24361c12c1a352f 44a61b600
6 a324l6c6c561a4b2d 851c2df11
9 e4b63b25d2a6b954395c746a4a356a91b614a23i8g6a41a2645b9 d20d358008828b263a180
9 e8d48c6a9b23f132e6b4a3a9b2a6a73a8d64a8f1d9b3d 2921114472607234c1838
9 b5c7a6b6a842c7a59c4a8d9675d8d9k1f1b5a7e4b21 20004003b8d87617161a0
9 a3b6a5c5f7c9e6f7g8d3d5c8b6e7a1g8c2a 91e380d85eea55049f798
9 f7i96a8e3d1f9a8c4f49n6d9i 0c2d672721d226c3090d0
6 c14341c2a3c6b6a5b24a1e3a 028d5da28
6 a6e3c5c1h6c4g 1408a19e1
9 78e3b9a4385a232b5b1817c526a469b1a5b53c4a1f3a75b8b19g8a5 d707f564403e0a4e062e8
9 d6a1f34c3a1d6f1a8a168c2d39c1b1e4b32f6e329 14c05269322d64cef76f8
9 f69c3b924i5c7a5a2n21a6c6f2b1a7a8a4d895a 0c566a7402a5f62cec6b0
9 b3b5h7f4g2h8b2a69a9b7a4a2a2j5b2b4d1c e8595ef1242302d0e3170
9 e86d8b9b7s21c3c8d2a4s3b1d 92dcce180b31eb694aeb0
6 52d6f321b1a52a43d2a5a3b 0332bc140
6 e5h4c1f4c1c432 a00b75c00
9 e5e8a6e5192c4a2b3a84a4b87a95a8b5a6c285793461g7a3a4d8a d22430450eab74008ef00
9 b4d8a3d7c7a8d26a3c8a62a624d848c69a31a9a6b3d31b7j a85a6330051421647b088
9 6783g9824l7f1i89b437h35d329c789b4b3a 797c3249914ffcf124988
9 k92a3e8c2a4f5k84132m3c92d2a63d c696f45e34cd651d0b6c0
9 a47a8d8n5o3f3c8a9d6d5h3d71b dd8fc14d91d42d02fc298
6 b6b5a5a3a2a31a24b251k31 000cdd1a8
6 b62b3a2a16b4e3j3d 867005517
9 b2956d8g931a2a6b2c4a7c18a65b2794f169482e36a1e7a9a21a 5318564594f3e8340a090
9 b38f82c9b1e3a2b5f76a5a3a2b2a694c6a84a92b257d9d2a8b1 39b6119fcfe7548f645c0
9 d7b68f2e5a8a198d5a7a63f5a5a6b94d3c9b7a8d43d7c 93a11162103ae82635018
9 g6n6g4b7a9a8f1e8a3c9f5b19c6a2f8 8619886f43e57ffe88b70
9 a2b9g4c85b3i26f2b9b76d1i1t 1ef5ef7c0541e30094bc0
6 c16a1a63a5c4524a561f15c3a c28618b75
6 a6a3m3a3645e4d5b b70e54914
9 3g4d4a1c45b2a37973a1d6a428c912a95764349a82a3c3c1d8b3a4b 11a716f3ca67fe0e7a660
9 c1a8e4b6a1b61a2b8b9578c1g7c3b2c7b241a59e5137g6a 1b88a82c1e98585b67e78
9 c95a2a6a9k7b1a7f64a54e7a867d1b8b2a4e8a6a2e7c c993efd430889d0f04028
9 3a6e1b2a9e9a3162a5b8g4b3p1b5f6a4b6a394d 2383c900f003331c1daa0
9 g9d9b8b49d7a31j5e1g4h1j7a6f 5f5e040002edd19c14f88
6 153a2g5b6a2a6g16331b5a 49431219e
6 e442c1g516i1b2a 31433ca00
9 b963b4b724a8a6b8c9d47b3a1a8d4a5f1a72a1a8a6a9a6b34d7381a56b 0e80687dd1f35cb334028
9 c7a6b4d54931a2b9c55c2b93a14f7a24b5b8g9f3e97a1b a31488959df11611c7048
9 b5i94a6a2d5h1c79a6b3d2j32n3b84c 506f225aa326a59872f58
9 a5b8c7b81a94g7c5a9m1k31d6e2a7b2b3e db91d8fc54fc66ca17c28
9 i278d6a4e18r4d1d52i4e9c2e 82511298af5b111a8c060
6 6a1b52b6a356a3a14d23b15g 539b80003
6 6d4g564c4a5e6g3 618e79a28
9 c527a31b3b14a7b2b3a8956a2a4b334d96h4a73g42f69b4a237a 324b0603636940df0f3c8
9 a2b4c7a5a17c2f95d91237c7c4a1a9b6a8a5a1a8b2b6d751c9f 517b4e2f14a319ede0bd8
9 89g4a7c16o3b778a6b91a9f5a1e3a6c3c8c8a675a1 183945009ff94950a0b58
9 a2g5f7j1b6b8e1h2a31b25d4d3d9a81f5 fb37a73503cb980160600
9 f5g7f4d8a7a5a1c2b3c4c9e2n48f8d 5048291c4a3c1390d9a38
6 a61b32c1c6b23d46a5b11a3b6 61e312018
6 i654c5b1g3d2b3a 0004b94b9
9 7e4a9b2a641c45a2a7a6c4b29e9267b2a6735b3a4b7a6b7a23f6948a57 5fc133725820842b05010
9 c6a8b3b3i423e2c37c63b1b1f56e54b2b8f97c6b 0a6a98006a300092dec08
9 a2a3k1b6e8k147d5823a8i3b617d8293d1a587 33dffee0c22342f11da18
9 h4e4b7a5b7e62c7b7a3c9c9b17f1n3f2a 90b8727d6119b38eac200
9 78d5o9d2a79g8a6e95f9o9d4e d824cc06553978bd61598
6 b2a6f5235416b1e3a4b265b 143517454
6 4c21c3c1e5b1b4j 180d40b9d
9 a819e4a672b81a23a58c8a45g9a8217c56b8c5c9d48b571c7a1495a 81d12ace5d1884c649b08
9 j3a75b9i31458a6e721e8a57914a859b76e68c97b9e 800406699a6cc0fd64f60
9 c5b1a753k4j2d6b1a7i9e6f92b1g5a8 08a226551033efca81b08
9 b6a3g54a2k8e1b5g4e1d859l5b7a8e 021561d6e40a110eb3030
9 c4a5f62p3b6c1h7c2f5k7f8d fbcaa8549c57b52b20230
6 3b5a6a513a4h365e3b354a1 005fd44bc
6 e4e5b4c6b4f262e 600f14628
9 a8c5f1b8c9b3a576a4a78a19a9a8a4a72e5a468c5143b13i439a25a bc0e9fc789c6e0e1b9598
9 4d5a2a5c4c68c31c658b21a91a43d22371a9a6a3a1d9a96a7i9d 9d7cc8ba0e400fcfd29d8
9 a3e689b4c3a8b6a34d42b3d2a3c73e6d8a5b1c382i6c 7486c16280000102fd440
9 a7f89b2b3r46b8f1k16k8f3c c2d08c3c4a151b0296c88
9 q55326p1c4d3c2j2j8b9d 8cdc2d2741cf433a69348
6 2a1c346a2a16a4d461b2f32b 180d469d2
6 a5d1a65b563b2c3g6f 02e48a2bc
9 a546a18a3c5a8b6a81a7e4b325b8d793a3759d2713f46k6a72a 8ff89bf51df692801a000
9 e7a417a924c545186c3a184d96d8a3a9c3e94c3a6h2e3c 21772b17ef437c9288920
9 e97c7c63a9a9h6d5b7c6b9a9b7a8c4c37a6b5b4d6a79e 10922b88b6d51cb976288
9 29b4d5a4a2i1j69b2k6b2a4b6g13c81f7a 2cd81c6484c7a361d4a60
9 d3c8j6k9g1l8c6d32d2g6b1b 7a16ea29bfd3ce19a01a8
6 14a6b56d41a3a5b5b6a3g2a4 9d76c002b
6 1a3a2b2g6f4g3c5a 180897527
9 a4759d63d729a29a6a5d1f4a8b7a53d4b7b83259c916g5a631c 88047d2793eb9d41b78a8
9 b67b3i4b8b3a7c9b76a2b7c4c6d8e94a72c4b23c36a185a9a 4578d070e46fac1ecac28
9 1c4g2b8a94c3a512e49a5b13g9b5g7a65f6a9g7a1 96e250ce953e874deb1b8
9 1f6d9b1g6a23a6h9e4i9a52c6d3j6c2 e2240a2027001b0f8e830
9 13g6c2a7h4j1c7g2h3b2c2k4e 950be2b1a004ff4c52798
6 a2b1a3b62b6325d4a3f5a613a 74001d492
6 a2a1m4d2a3d1b5c 90abae1a8
9 a2569d1h7e8a62a7c461f2a9a89a2637a3415679289a2d5b7b1a6b 1113082d6bc4244060b28
9 87a2g186e3a54a891g8a7e61a4a3a589a7d8e586i19b8 63b7b37e265ebb1605620
9 g6a4i1b68c1a8b97c3c2b66d41d6g5b4a6b28439a5a7 0b828051d0b99415ca198
9 9a6d783h75b1d1d2c4c7a2k2d7e7c1g4b7 335ba2c283d2a6b7fcb90
9 f7e5d4e9b6r4i56b83f3b8d9c41 27a0a14c569b5c0d47000
6 54d21b4b6c5435f3a43a46a2 143183146
6 a2a6h24d6f3b2g 143185183
9 718d6a32k6a7a85a9423b1c179d7a85c9a67b8a23b56c9d3a7b6 70a6353d1d45c74040610
9 a1c6b3b27d66c4178a3k2a3a4b2d369a6e25248i982a7a 4155d161f800024f50d28
9 7b5i4e2b8a6b9b3c866e2b4a7e1b4d68a7a4a9g28c 90836103084433d7f3138
9 d3l1g6a27e1c1a7j7e4i1a43a1f27 c575c7c0060634ca0afc8
9 j91i2c718c27n4c2g3f7e1f6a ff812c421150a045028b0
6 46a1f2d43b345a2a43a1a2c4a fffc00030
6 g6g2f1b4e2c3 e4a140d80
9 5e1b1a8a3b2a9a28c6b9b1f1a4a3a638d29a2a948b35456b3e3b5c ffd6ef341099cc51c6600
9 5a4a81a9h1b8a6c3d94a6b2a9b6d65b7b1b3a2a164d9b87h9 5f40a954ad288af047960
9 5a19a7b4f7b27b4a6a5b5c168g23d8c7b45b2j1b6e9 46e316a3018020e7bb2f8
9 b69a31d1h7c9i1a3g6f57b4a83d6l4b2a bf0b9e8180031dab6c5a8
9 n8j763a2a4j2j9e2b5a4a13m 466ee7b29a4beff322888
6 3a6f3b5d14b5a36c4b42a3a 600018b6d
6 j35c4h5a1c4d6 740c0088f
9 d28a75e768b48b52h9a3a2b3b6a9b25a7a8c6a3j96b359214a 4ecf130c1d82503194748
9 a132a87c2a9a63a4b7d8a3h1f5c6d27a3456c87c23d61b753a 2a450a1b3c6571fd4f7d0
9 4b8c6c8a6b4b1c3c7a3i18a23d9b67f9b65c284i29 08a303a0f0f04c715a228
9 g9b89c4n3a18b8a2c1c1e7a7b14h3b6a9c2d c00600a8a062c6cb38de8
9 3j6g2n5d32e3d7f7b8d1f6b4d 542e5414b8dc6472d2cc0
6 2c411a45a254d6b4b4b3b356c b40b8024a
6 f53b1f3g5b31c5b 8a10ed88f
9 2a4817d916b8a7b84951d2a89g34i4a8a1a74a3b387e44d8c 653af42093260b6a3bbb8
9 a5c6d8e32c8a46a1a9f7a1a7c2b4c3c8d5a4a4d2b696d21a 8ae8487300ae1ff563d10
9 a89c56i915d2e193c6b82e1c48c4g3g5a6b3b8a 2d0623e3038614ccd8370
9 b5b81b86i1b3l15f8b78d1l9b76h15 6aad84e5c19ab54df04b8
9 h7c4a6c4c2m9e4k5d1c3g2g1a 0050341f3d85ed0904180
6 6b231g53e6b356b14314a2a b6d02db40
6 6c2f6k3e5a1b3a cdd02e000
9 j24d3b13b4258b76a3b229b5c6b61d546c5c378a4b191a2a3d 80833f05c602a8b1ffb40
9 a54a81c7e4f2a1a7f3j464d9a5d785d9c8b5781e 6a935e05c5a060a8bc7e0
9 c412b3a6f4f7b3b168e69f8c3k783a2b5b6a7c3a1 9b6ef3400000b8d007c00
9 d7e4j4a9a871a6m5f7c8b7a5b64c2e739c2a 825d37151fd1c484b27a0
9 a8i6b5c5a1n7b3c4b8a59a4a3d3b1o4d 03018060a8b5113c54208
6 c4c342f1b1653a1623d5c 143183185
6 j12b62b32h24f 31715b005
9 a9341a85a6b75c4b5a3d5g7a7b45a82a8e4h6846a3891c5e3a a00d0a5e4ec2c96c61430
9 842a9b1c3i8b3c7a519c4a57a319b1d5f78b1a67c8a4b143b5a a9d3c6afb43cc92042ca0
9 e42b7g6d6c7f67b186b9k4g91a6c32e3a54a bb879d118292017b94f88
9 n37b4d82l98n3d39e41d5d2a3b 656fa67965cc422102b20
9 b5j9a83h6k4d2j6d6c9p78 340e28736812e5e4f5308
6 5a2c1a62a3b134i5a3a32b6a 02e3d7d80
6 51b3p3a2e3b1c 90c88abae
9 f25a7c26a4a52b8b63a5h463a81b3e4b16a94a73a43a6c9b7b35b4 b908201a3e40dbf373b78
9 a2c1c1c3d5e2c5c8d81e3b257a19a21c4b5b635i26b 00261403016079723e700
9 f64b94a3f684e6f75b26a19g2a5e5b6a75a849d8d5a f0cd90d02032113dd73b0
9 a9b86d4u2a9483c92l1b9e7b4b2j 0eb99b193b379e8601000
9 e9f8a76d8e2a1j2b8a6f3q5b6h e113844c2c0a064c88640
6 42f3a4a14c5a3c1c1c61a54 78002b5e2
6 a3b56a61b4h3b53g5c 00579d143
9 a1g3a4a15b8b6a9b152e17c31a2e7f49b36b16b2b3a47b94c2 ed87c74672e195ae7e208
9 5c86a1a4c1a8c1a5c3a64a1a83c91f75c9b1135a2b6a2a6a9b7a97g 86615af94f7e588667298
9 a3981a6i1f5n3b4b6a751c23c2a8a6f1b2c6c8a 57c12f0bd35eb7d476060
9 4c3e2h5b2c7a9a3b2a8a1c8c2j15f6h8g 07628182d08d9376e0f38
9 b27a4f9c2e8a4d5b7e6h4v9c1c7b 62a110b8f88c20004f840
6 a6b4a4a1a2a35b6a1c5e1a51a6b 036e52740
6 d24c1b15e4c52d1c6b 18019dbb3
9 b41c5a7d3489g61b8b2a93a3c8b7a7b94a2a4a3a7a9b851b6c6b2a1b5 e352198d894523e39fbb0
9 3814b567a9a76b8d358f2b83b19i84a1b476a8a2b1h9d47a8 aaab3e1996c20392880a0
9 f6f36d6f53b6e5e8b1823f3a56a7b6a79a3b8925f 0ccd0ad757b0a1087c320
9 e48n8k9a2a6e7c9e8e3a8b9a28a1a6a8g d43c8eda92def40030ce0
9 3b9d8a4n1j97h8a6l65l3a4c b154827a6e326bd583610
6 1a5b32a3c51a23a4a2g61651c 1450c60c6
6 e65k1c35e3c6b 4945cf01e
9 b6a2f54a3a92a2a1d746823b1575h1b5a378237b1b454b7c1c5b7b f1a22ee19aee01d630000
9 c6b2745c1a38a7b8a21b39h1d4a2e173a2a83c4b3g6b19d 6b23ba12134719740aa70
9 b8c4c7a4a2g75a2b1b5734i2a4h2a7d17a1b9d3g a944389532823bbacfa58
9 c6b4d4d1i9a5a8a3b12d4a3b9o2a3c1b4i 642f29c78fc6d63252980
9 a1a5e4b7d17a6d2a1a39g7g2b6a5v2c1b 601033c472101165e9000
6 a43a2a1e2a1a64a361a2g12c 9e7143143
6 c53d64e5f6c4b4c6a 0283d2d40
9 b4a7d1824965c538126b4c58c62a1a9a545a1d8a3n1a521b6c8 0c30f81c7fe832d2a6110
9 f7a4a854c6d9c5a3b6e6b7b9a5h8a1a5a9a7g591a9a16a28a 890464b15f35ad9587738
9 a5j52a16e79a4d74d4a2d5a7b1c8c9h8a17a9b7a2b81a cd4d69b558307ee205128
9 h886a31b92n1b4k4a2a3e2b9g8b5f8b 7cf96d8ec9c548c1a83f0
9 h1f7m1a5d38b6b1a6d1a5c2a7a6t 0c73dcc190a008ef73568
6 614d2d1e362b1a36415a51c c30851851
6 5f1n4a4c12d3a 000cde1ab
9 i43c6a2c58c34a1b4759a9a2a8a3a65a7c4a827635a9b3g7a5a7b6b 60000b0fa941a80078c80
9 a1b9a2a7b6d53a2b8i83c5a2a7c96b31d3a8b5b57d68e5a739 86c55fc49f6941fca0e88
9 e196c6e7c96c532b9a8c1e536d3c5a3f2c465a8a4a5e c6c52c621f150643c5358
9 7a36h7i3c4c3d9c49b8c7b6i9b15h6g 01cf7e6eb8c608034c6d0
9 b2e3e1c4b2g3a12a4l9b3l9m475a ed3339dc0a00c36084ee0
6 b1a2d135a15b24a2b1c2b1a3c aed75b000
6 4j5e4b4c2a14c4c2 bab006003
9 b34a1a7d5c31a1a63a85439b4a1a7d73a6b6c5c278b4c1a675d5391e 616a8a47a4e9a3f237420
9 b5a3b9b2b8c5d1b2b37a6a94a46e8b9a4c6i6359h63c5a d9d199bc4c4e3592443f8
9 d9a7f8b1f7a5b617a8c73d56e6e2l6a2d8231b 1efc33451d4206e0d59c8
9 n1g6a5c48b3b6a36d49a7i4e889f7d38c 361e8017e4430449d3420
9 d4i26c7c1b5j17i9k8f3h8b6a 430000100c18d0fac3a58
6 a6a421b2e6a4c461a62d5a3a6a bae0c60c6
6 4a165e2a63a5e3n 86116e3e4
9 4736c1d93b5c5b1a3b5c21f7a62a826e3698753241c89b6a5a7b6398 6ce1428d002f50a8e4b28
9 5a2798e9b3a5a34d19a97e2a1b4a9e4876i7f8b3d2b4b 6c1809159b7927d96b208
9 d4a7a8a63b95b8l3a8b2a5b761c7c3a93b9h4f12f 79e6ef0e5b020bdf51e50
9 g6b2a69b4k1a93b2f457b4b5f4b9c9a13d5i 54224b6b8d09e72000880
9 c6b7l1b3j9g6d2e7a1e8b7b9d5e7c 02b55ae525e43d52421d8
6 253a1b1a25b4e62c4a15a2a2b3a 3c9140289
6 n14b4d1c5c65c d5da28630
9 e659b5b8b7c793b2a57f98c9a71c1b7a3e63b4b45a9c93524a16a b9a01e6c9c9816851f608
9 h7517d2c83i9b3b2a7351699a1a28b51e4a6b591c2c4d1 db9dd7337182107ab7210
9 b7c4b9a2a84f32h37m7c9b3a3a4f1a963a742c78c ac74722187afaf0c4a090
9 3b1b2b96b5a3n8i39d1i93b4d6e5d6d 22068f929f982df555a18
9 e1e5h7a2a9o643d4l2c1d53g1a4 d45aa38d11d0cc6538360
6 b23a4c126b15a2b36412d3c2b c00b40297
6 o3a43a4a5a5b1c6a5b 5e7b4001d
9 c5c7b753a49b4b8972516a273j4b3914b6d76b1c63271a4a8149b7b b3281103a5b390e5595e0
9 16b73d4a1a5a7b35i7a2f5a6d2b1d8a92c3a25b8a7a9a14b7b5 40a4f423feffed1ce6a08
9 15j7f43a9d3b4b1a2h8f4d8a2j3c9c8c 64084f26c271e812bd5a0
9 a69j2b6f4q8b2a2e9d2c7a8b7c4h36 52699c734233ac004a4c8
9 d6h1c35e1b9b6b2w9f4a58e9b7d a4eeda9c80a47f05df790
6 c5b5c3a31a2b25641c3b616a3b b40fcaa30
6 e4d1a1e32d5b1c1d 1831459e2
9 89a723b65139a6b22b81b3c9a6a3b1c3d63b9g3b7a8b128c33d9a2a ca38afc01101c02034400
9 a2f16c1c9a7a49a3b5b9b6e2b5b3b5d24a71l45c3b9a7 f48ce357bd8420d559d88
9 j6a349528e21a93f9g6m1b5f2a7c5a24b3b 6b18df05da2f9ce8626b8
9 f85c6c14e7h5b8h96a1b8c55k5e69c7c f5a4123990db9437b4c88
9 d8c36j8b94g7b6i8h1l9i5c a000180ea092dbba77000
6 f24a156e215263a31e2c1 9e201b8bc
6 5a1a4d615k4d5f6 628e61e51
9 a6d1d8d45a2g3a61d21a73256842d6a714b23871b3e28a7f9 7700460f50f847d76f048
9 7g1b4e53a5a96a7f1c2a795c6a396f7c8e8c2c2b6a74a 990ee9c00048865d10090
9 82b6f7b1a3b9e679c8d3a6a7j37a7g2c7b6a9e9753 180630104438c45b8e5d0
9 b1a47a2c4a1j1a4b8g3s5b6d5h397c2 7781bf8762708a862e780
9 d2b6a4g1c1g72a1j5d6a3r3h2b f18ab0e5b67368240fc30
6 5b462b4c6a2a4f6a362c2a634 8620f6d43
6 a5a1e5i2a35b3b1b1d 6188baa30
9 a24b83a5b34659a25g7d5b962a1a4a57k679a42a1b5b1c9a257c4 a9f1ead8f6255e8000cd8
9 59h2496a5b7b5i59i87b634d9139b5742b5e3b2e5 ec3e9ae00e0002a2b22b0
9 a291b7d4b2a69b5a8b4a29d5e2a3c4b51k2a54f19d1c 01014012ed7b014a87718
9 f6c2a4f3d8j7c3a7c3a48d1l79a5i69 4166a9c6cf5001f3fb4d0
9 c9i5a1l7a12b6f68b16q1b9a7d86e c92c2555622bb16ffd660
6 b5b44e5b6a1a6b4a6a1b225a31a 0184baf0c
6 a5a1a21g5f5f6d3b 324f24a18
9 b3a2b691b63d67a94b8k1i78a3a1b245a6a3a98a3c7236a782a95 72979de830896142c1008
9 b53a17b9c4a5c2a5h1e3a9a5a2d4d1a2b4a5c746e5g72 4d03950b49aafc253ecd0
9 d2b1a62b81b71g2d7i2b6a7d5b23a1a67d6b71e25a96a 140036700005b2957f6b0
9 e7i1e8e7d8c8b7f5b1b7d1b72f4g7a4b 8d7b4296357c8228a74a8
9 b8b6a3b9a2t5i1s5a9c2e8b69a 1823188ad208199856220
6 b1b463a512c3j3a6c2143 c1848a628
6 2e3b1i1d63f2c 6ee3fa000
9 f19c7f8a921a4b7c4582d87a6196821a9c91b587c76a2d5a87e 980164a0eb64045a12920
9 c4b29g8a66b82b3a9b3b6a2a25b431f2c2e9d92h94a528 552a71b0b1fc042f57798
9 a275b1a8f4b1b83d2a1d4a5d1i3b7d598c27f1f5 0000059d44b3580140778
9 a1a9g6l9e6a54d783c9c12e5b6a8e7c4b9b8d 0f0a2866dd78547fa71b8
9 d9b5d7a5e3b8t7a2a9c4c1g5b3e6c1c 8ab0d2a12422580641808
6 a52a46d5d4c4a56a4a6a35a2a6b 780740eb9
6 d3c4d4d51a34b5a6h 3e116e864
9 1c49c7a9b6c6425b9a39c5g2b5a9b5a9a6a4c9b84a56d197g25 3048b0616fc3e2e0f9060
9 a5f8c4b6f1h81d1b6a9a47a65f3f1e58c6a128a57 2e0b48a419c923edb6038
9 1a9d78b3c9g9b32b36a7c4b786a2b6n96d2a5a9g7 e0f8da5414694f8deee20
9 1f8b2f9u5d2d79e8d1b62e3a41e5 30331748f410320c05008
9 1b6s35b8q3d1b2o3b4a2e1 956fa058e099f120bd000
6 6a5f5e6a556a4a23a21d62a3 e49861628
6 b4a5f6a65b43d5l 0005fae97
9 a9b4b5a1452d87a3859b1a8a9b1c1b8b3c7136c4316j386a6a87e 0b24385d33037ee073840
9 d2d57a41a2c3f4748e26a5b4a9739i9a467b4d1a2g9b 0da239a434a8bf4c014d8
9 c5c17b7a8c42a1c8356i79a2e8b1a7e1b6a2l35a4b 2400123b3003ee68a20e0
9 a2b3c11d6c5i9e3c86e3i7a14f2c1g26b 6a3445afd0c2222518428
9 d3o24b7c1b2d2i7g6c5b4g3e1e d1a98f4a2cddd180006c8
6 a4c11624356c42a24j5a1b 6c002b76d
6 c4d6a35b4d5a3g3d1a 5d2146512
9 b5a4b9b639d791b7a3d6a957323a24e579c6b23l1b365a2391b 6f830960079c141624400
9 71e6e16792a964a3a1c3729b1h5a7d2d9a341a74a71b9f5d 80eb0f009af546fb27dd8
9 a1g7h2a3a98a4c2b6c5d32a813f6c621e1b9b4a8f2 ad1af1dea595b48023010
9 f5l8a9e3f1c2g6a8d5a3g4a1a3d29e36 4616b43e4584d37ccb4a0
9 i9d7l4d8d9o6f23b3c5f6c7a 48d01b40a9cd7c911bd40
6 46b5a512a6c12b2356e5e32a a2da28a2d
6 b6h3d41a4a2e5a4f c00479c28
9 c4a16a7b68a3a14e79f1a74a7b34b696b27a3a12a7a56g8a19e3a2a6 2140b4d85b6052a6668b0
9 5b98a3h185a28a1579b84a3c7i7l9a25b5a8b4b8b3546b 49ccc42535d8168a28000
9 59b3e1f3a7a8g5a8a9679d5c7d9b84c1d1b7b6h4b 73e5d81f362edf6e03680
9 a8k2b4c1d6f76e15a9f4b1a312e6g8j da55935c0242412510c00
9 g1a8j1g4a1e9c7h2b64c3e7a4f2d9c 0817104994cd000191278
6 a1b4g5e26a153a5a4a6a4a21a 9e48a2185
6 a415e4i2e13g1a 02e9d701e
9 3b46a2a5b98a5b665a2f4b5a9625c1a8a7a6294b539a6583b4f5g46b bd3483cba31e4c7cd6310
9 a6c1e59b2639836a214a52b1c8h4a34c6a5c23b9c1b5a363c6c2 1844ce628542827120ae0
9 b5f7a6c5a1a1b2a3a7b4e55b9b4c91g4e5e4b9a2a73a9c 20283b01f62b43f496428
9 a7a8f8d49c1c8a7c4b9d92g6d4a7i2n2a f58e859c9186323c50920
9 b3b6k3g2a7f426d3l5b2d998f4i affbe04ab89939ea001a8
6 b5g5a3165a4b436c2a1a631b5 b40033780
6 i2d3a1a5i2b4a6b 0d8489451
9 a3a7a4c6c25a3a5b1c24b2b8c9b45c31a397d3e7a2a9c7a4c5a4b9a 505029bb7501570c4fb18
9 25a187a4a7b4695a2b8b2e6c2d4a7c6182b6e57d8913e7b7c3b 078c3242c9b0f2d465670
9 2d1h5j2c6b2e481a29h8d2b9e6a8a3a4b13d 00e0c0117891848987c00
9 2a3d15d21e8l9j2e43a8a6a837f6a25a7i 96048eab503008cf2a2a8
9 a53n3d2b8e1a32a6d4c3e6k5d2e4c95a 6cc6192001800240747f0`.split('\n');


// The daily sudoku. The page around it, the streak and the week come from the studio site's daily/shell.js.
// 52 weeks of boards are stored. Every year after that, the same boards come back shuffled in ways that keep the rules
// (rows and columns moved inside their bands, partners swapped or renumbered), so they never look the same and never run out.
const Days=(()=>{
 const rng=s=>()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296};
 const mix=(a,r)=>{a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a};
 const seq=n=>[...Array(n).keys()];
 function base(i){const[a,g,p]=DAILY[i].split(' '),n=+a;return{n,g:[...g.replace(/[a-z]/g,c=>'0'.repeat(c.charCodeAt(0)-96))].map(Number),p:[...[...p].map(c=>parseInt(c,16).toString(2).padStart(4,'0')).join('')].slice(0,n*n).map(Number)}}
 // how hard each weekday may be, Monday first. A shuffle that lands outside its day is thrown away.
 const BAND=[[32,50],[52,80],[95,124],[125,149],[150,172],[173,192],[193,260]];
 function make(day){const o=base(day%DAILY.length),lap=Math.floor(day/DAILY.length),{n}=o;if(!lap)return{...o,s:Eng.grade(o.g,o.p,n).end};
  const r=rng(Math.imul(day,2654435761)),{bw,bh}=Eng.geo(n),[lo,hi]=BAND[day%7],order=size=>mix(seq(n/size),r).flatMap(b=>mix(seq(size),r).map(x=>b*size+x));let l,q,off=1e9;
  for(let k=0;k<40;k++){const R=order(bh),C=order(bw),half=n>>1,to=mix(seq(half),r),num=[0];for(let v=1;v<=half;v++){const t=to[v-1]+1,f=r()<.5;num[v]=f?n+1-t:t;num[n+1-v]=f?t:n+1-t}if(n%2)num[half+1]=half+1;
   const turn=n===9&&r()<.5,at=(a,i)=>{const a1=R[Math.floor(i/n)],b1=C[i%n];return a[turn?b1*n+a1:a1*n+b1]};
   const x={n,g:o.g.map((_,i)=>num[at(o.g,i)]),p:o.p.map((_,i)=>at(o.p,i))},y=Eng.grade(x.g,x.p,n),d=Math.max(lo-y.score,y.score-hi,0);if(d<off){off=d;l=x;q=y}if(!d)break}
  l.s=q.end;return l}
 return{make}})();
if(typeof document!=='undefined'){
// Restart lives here rather than in the page, so the page and this file never have to change together.
const re=mk('button','',$('acts')),again=mk('button');re.type=again.type='button';re.id='re';re.textContent='Restart';again.id='again';again.textContent='Play it again';$('next').after(again);
let api,l,hist=[],sel=-1,high=false,notes=false,tip=null,say='';
const H=()=>api.h,cur=()=>hist[hist.length-1],seen=(v,c)=>Eng.atHigh(v,high&&l.p[c],l.n),isWon=()=>Eng.won(cur().b,l.p,l.n);
function load(a){api=a;l=Days.make(api.day);const h=H();hist=[{b:h.b?h.b.slice():l.g.slice(),m:h.m?h.m.slice():l.g.map(()=>0)}];sel=-1;tip=null;say='';notes=false;high=isWon();$('daily').style.setProperty('--n',l.n);
 $('rule').textContent=`Fill every row, column and box with 1 to ${l.n}. When the tide comes in, each number in a pool turns into its partner, and it must still be right. Partners add up to ${l.n+1}.`;
 $('how').replaceChildren(...[`Partners: ${[...Array(l.n>>1)].map((_,i)=>`${i+1} and ${l.n-i}`).join(', ')}.${l.n%2?' 5 has no partner, so it never changes.':''}`,'In any row, column or box, partners are either both in pools or both on sand. If one is wet and the other dry, the tide breaks it.',...(l.n%2?['Count the pools in a row, column or box. If the count is odd, 5 is in one of them.']:[]),'The small number in a pool, and on each key, is the partner.','There is one answer, and you never need to guess.'].map(t=>{const e=mk('li');e.textContent=t;return e}));paint()}
const keep=()=>{const h=H(),{b,m}=cur();h.b=b;h.m=m;api.save()};
const push=x=>{api.begin();hist.push(x);if(hist.length>400)hist.shift();tip=null;say='';keep()};
function put(v){ // v is the number as seen on screen
 if(isWon())return;if(sel<0||l.g[sel]){say=sel<0?'Tap an empty square first.':'That number came with the puzzle, so it stays.';return paint()}
 const u=cur(),b=u.b.slice(),m=u.m.slice(),k=v&&seen(v,sel);
 if(!v){if(!b[sel]&&!m[sel])return;b[sel]=0;m[sel]=0}
 else if(notes){if(b[sel]){say='Erase the number before you add notes.';return paint()}m[sel]^=1<<k-1}
 else if(b[sel]===k)b[sel]=0;else{b[sel]=k;m[sel]=0;for(const q of Eng.geo(l.n).peers[sel])m[q]&=~(1<<k-1)}
 push({b,m});if(isWon()){api.finish();sel=-1;notes=false;if(!high)turn();else paint();api.draw();setTimeout(()=>$('share').focus({preventScroll:true}))}else paint()}
function turn(){high=!high;tip=null;say='';paint();const B=$('board');B.classList.remove('turn');void B.offsetWidth;B.classList.add('turn')}
function hint(){const{n,g,p,s}=l,b=cur().b;if(isWon())return;api.begin();
 if(tip&&tip.v){const{c,v}=tip;sel=c;notes=false;high=false;H().hints++;put(v);return}
 high=false;const wrong=b.findIndex((v,i)=>v&&v!==s[i]);
 if(wrong>=0){sel=wrong;tip={c:wrong};say='This number is not right. Erase it and have another look.';return paint()}
 const r=Eng.step(b,p,n);let best=null;for(const x of r.s){const w=why(x,r,b,p,n);if(!best||w[1]>best.w[1])best={x,w}}
 sel=best.x.c;tip={c:sel,v:best.x.v};say=best.w[0]+' Press Hint again to fill it in.';paint()}
// words for a hint, and how good an explanation it is
function why(x,r,b,p,n){const v=x.v,q=Eng.flip(v,n),u=x.u,here=p[x.c]?'in a pool':'on sand';
 if(!r.lvl)return x.how==='only'?[`This is the only place left for ${v} in this ${u.k}.`,2]:[`Every number but ${v} is already in this row, column or box.`,1];
 const K=Eng.cands(b,p,n,false);
 if(x.how==='only'){const alone=u.c.every(c=>c===x.c||p[c]!==p[x.c]||!(K[c]>>v-1&1));
  if(alone&&q===v)return[`This ${u.k} has an ${u.c.filter(c=>p[c]).length%2?'odd':'even'} number of pools, and pools fill up in partners. So ${v}, which has no partner, must be ${here}. Only this square fits.`,4];
  if(alone&&u.c.some(c=>b[c]===q&&p[c]===p[x.c]))return[`In this ${u.k}, ${q} is ${here}, so its partner ${v} must be ${here} too. Only this square fits.`,5];
  if(r.lvl<2)return[`Partners stay together: both in pools or both on sand. That leaves one place for ${v} in this ${u.k}.`,2]}
 if(r.lvl<2)return[`Rule out what is already in this row, column and box, then anything whose partner is on the other side of the water. Only ${v} is left.`,1];
 return[`A tricky one. Pencil in what each empty square can be, and cross out any number with nowhere for its partner to go. This square has to be ${v}.`,1]}
function clashText(x){const f=o=>`two ${o.v}s in the same ${o.u.k}`;return x.unit.low?'There are '+f(x.unit.low)+'.':x.unit.high?'Fine at low tide, but at high tide there are '+f(x.unit.high)+'.':''}
function paint(){const{n,g,p}=l,G=Eng.geo(n),{b,m}=cur(),w=isWon(),x=Eng.clashes(b,p,n),B=$('board'),foc=document.activeElement&&document.activeElement.dataset.c,D=api.done;
 $('daily').classList.toggle('high',high);const lit=sel>=0&&b[sel]?seen(b[sel],sel):0;B.replaceChildren();B.classList.remove('turn');
 b.forEach((v,c)=>{const r=Math.floor(c/n),k=c%n,e=mk('button','',B),t=seen(v,c),bad=x.low.has(c)||x.high.has(c);e.dataset.c=c;e.style.setProperty('--r',r);
  e.className=[p[c]&&'pool',g[c]&&'giv',k<n-1&&(k+1)%G.bw===0&&'br',r<n-1&&(r+1)%G.bh===0&&'bb',c===sel&&'sel',tip&&tip.c===c&&'tip',bad&&'bad',lit&&t===lit&&c!==sel&&'same'].filter(Boolean).join(' ');
  e.tabIndex=c===(sel<0?0:sel)?0:-1;
  if(p[c]){const N=(a,d)=>a>=0&&a<n&&d>=0&&d<n&&p[a*n+d],U=N(r-1,k),Dn=N(r+1,k),L=N(r,k-1),R=N(r,k+1),z=mk('i','wet',e),q=(a,d)=>a||d?'0':'32%';z.style.borderRadius=[q(U,L),q(U,R),q(Dn,R),q(Dn,L)].join(' ')}
  if(v){mk('span','d',e).textContent=t;if(p[c]&&Eng.flip(t,n)!==t)mk('span','q',e).textContent=Eng.flip(t,n)}
  else if(m[c]){const z=mk('span','nt',e);for(let i=1;i<=n;i++)mk('span','',z).textContent=m[c]>>seen(i,c)-1&1?i:''}
  const nl=[];if(!v)for(let i=1;i<=n;i++)if(m[c]>>seen(i,c)-1&1)nl.push(i);
  e.setAttribute('aria-label',`Row ${r+1}, column ${k+1}, ${p[c]?'pool':'sand'}, ${v?t+(g[c]?', given':''):nl.length?'notes '+nl.join(' '):'empty'}${bad?', clash':''}`);
  e.onclick=()=>{sel=sel===c?-1:c;tip=null;say='';paint()}});
 if(foc!=null&&sel>=0)B.children[sel].focus({preventScroll:true});
 $('pad').hidden=$('acts').hidden=w;again.hidden=!w;re.disabled=!b.some((v,i)=>v&&!g[i])&&!m.some(Boolean);
 $('pad').replaceChildren(...[...Array(n)].map((_,i)=>{const v=i+1,e=mk('button'),q=Eng.flip(v,n);e.append(''+v);mk('small','',e).textContent=q===v?'stays':q;if(n-b.filter((y,c)=>seen(y,c)===v).length<=0)e.className='out';e.setAttribute('aria-label',`${v}, ${q===v?'stays the same at high tide':'partner '+q}`);e.onclick=()=>put(v);return e}));
 $('msg').className=w?'win':'';$('msg').textContent=w&&D?H().again?`Right at both tides. Your first go, ${api.clock(D[0])}, is the one we keep.`:`Right at both tides, in ${api.clock(D[0])}.${D[1]?'':' No hints, either.'}`:say||clashText(x)||(high?'High tide. Every pool now shows its partner.':hist.length<2&&!H().b?'Tap an empty square, then a number.':'');
 $('tide').textContent=high?'Let the tide go out':'Bring the tide in';$('un').disabled=hist.length<2;$('no').setAttribute('aria-pressed',notes)}
// The first go is the one that counts: the clock and hints carry on through a restart, and a finished result is never replaced.
const restart=()=>{const w=isWon(),x={b:l.g.slice(),m:l.g.map(()=>0)};if(w){H().again=1;hist=[];high=false}sel=-1;notes=false;push(x);if(!w)say='Started again. Undo brings it back.';paint()};
re.onclick=again.onclick=restart;
$('un').onclick=()=>{if(hist.length>1)hist.pop();tip=null;say='';keep();paint()};
$('er').onclick=()=>put(0);$('hi').onclick=hint;$('tide').onclick=turn;$('no').onclick=()=>{notes=!notes;say=notes?'Notes on. Numbers go in small.':'';paint()};
addEventListener('keydown',e=>{const n=l.n,k=e.key;if(e.target.id==='text')return;
 if((e.ctrlKey||e.metaKey)&&k.toLowerCase()==='z'){e.preventDefault();if(!isWon())$('un').click();return}if(e.ctrlKey||e.metaKey||e.altKey)return;
 const a={ArrowUp:-n,ArrowDown:n,ArrowLeft:-1,ArrowRight:1}[k];
 if(a){if(document.activeElement!==document.body&&!$('board').contains(document.activeElement))return;e.preventDefault();if(sel<0)sel=0;else{const r=Math.floor(sel/n),c=sel%n;if(a===-n&&r||a===n&&r<n-1||a===-1&&c||a===1&&c<n-1)sel+=a}tip=null;say='';paint();$('board').children[sel].focus({preventScroll:true});return}
 if(/^[1-9]$/.test(k)&&+k<=n){put(+k);return}
 if(k==='Backspace'||k==='Delete')put(0);else if(k==='n')$('no').click();else if(k==='h')hint();else if(k==='x'){if(!isWon()&&!re.disabled)restart()}else if(k==='t')turn()});
DailyShell({key:'ebb-and-nine-daily-v1',name:'Ebb and Nine',title:'Today’s sudoku',what:'sudoku',url:'https://sebharmsworth.github.io/seagullscantfly/daily/sudoku/',load,note(t){say=t;paint()},
 result:D=>[`🌊 Right at both tides in ${api.clock(D[0])}. ${D[1]?api.plural(D[1],'hint'):'No hints'}.`]});
}

})();
