// Standalone Node.js standard-library reproducibility check. Carbon parent credited in README.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
const HERE=path.dirname(fileURLToPath(import.meta.url));
function expand(table,N){
 const p=new Map(),C=193n**BigInt(N);for(const row of table.residuals){let q=new Map;for(const t of row.terms){const k=t.monomial.join(","),v=BigInt(t.coefficient)*C**BigInt(t.parameterPower);q.set(k,(q.get(k)||0n)+v)}
 for(const [a,v] of q)for(const [d,w] of q){let key=[...a.split(",").filter(Boolean).map(Number),...d.split(",").filter(Boolean).map(Number)].sort((a,b)=>a-b).join(",");p.set(key,(p.get(key)||0n)+v*w)}}
 return new Map([...p].filter(x=>x[1]!==0n));
}

function serialize(poly){
 function mons(k){return k===""?[]:k.split(",").map(Number)}
 let rows=[...poly].map(([k,v])=>[mons(k),v]);rows.sort(([a],[b])=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length});
 return rows.map(([m,c],i)=>{let factors=[],j=0;while(j<m.length){let k=j+1;while(k<m.length&&m[k]===m[j])k++;factors.push("x"+m[j]+(k-j===1?"":"^"+(k-j)));j=k}let a=c<0n?-c:c;if(a!==1n||!factors.length)factors.unshift(String(a));return (c<0n?"-":i?"+":"")+factors.join("*")}).join("");
}

function transform(old,N=82){
 if(old.variables!==141||old.residuals.length!==119)throw Error("wrong parent");
 const removed="outer_shift_inv", ren={slope_correction:"scaled_slope_correction",correction:"scaled_correction",outer_inv_weight:"scaled_inv_weight"};
 const coords=old.coordinates.filter(x=>x!==removed).map(x=>ren[x]||x),index=new Map(coords.map((x,i)=>[x,i+1]));
 const q="inner_weight",z="outer_cover",h="scaled_slope_correction",s="scaled_correction",m="scaled_inv_weight",c="x155";
 const replace=new Map([
 ["tower.slope_correction",[[1,[h]],[1,[q,h]],[-16,[z,z]],[41,[z]],[-25,[]]]],
 ["tower.correction",[[1,[s]],[1,[q,s]],[-16,[z]],[-16,[q,z]],[25,[]],[25,[q]],[-1,[h]]]],
 ["tower.outer_inv_weight",[[16,[z,m]],[-25,[m]],[-4096,[z,z]],[4096,[z]]]],
 ["tower.common_weight",[[1,[c,m]],[-1,[s,s]]]]
 ]);
 let rows=[];for(let row of old.residuals){
 if(row.name==="tower.outer_shift_inv")continue;
 let terms=replace.has(row.name)?replace.get(row.name).map(([v,names])=>({parameterPower:0,monomial:names.map(n=>index.get(n)).sort((a,b)=>a-b),coefficient:String(v)})):row.terms.map(t=>({...t,monomial:t.monomial.map(i=>{let v=old.coordinates[i-1];if(v===removed)throw Error("unreplaced dependency");return index.get(ren[v]||v)}).sort((a,b)=>a-b)}));
 terms.sort((a,b)=>a.parameterPower-b.parameterPower||(()=>{let x=a.monomial,y=b.monomial;for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length})());
 rows.push({name:row.name,terms});
 }
 if(coords.length!==140||rows.length!==118||coords[0]!=="x1")throw Error("count");
 return {variables:140,input:1,parameter:"C=193^"+N,coordinates:coords,residuals:rows};
}

function statistics(poly,table,N,body){let support=new Set(),degree=0,bits=0;for(let [k,v] of poly){let m=k.split(",").filter(Boolean).map(Number);m.forEach(i=>support.add(i));degree=Math.max(degree,m.length);bits=Math.max(bits,(v<0n?-v:v).toString(2).length)}
 if(degree!==4||support.size!==table.variables||poly.get("1,1,1,1")!==1n)throw Error("degree/support/content");
 return {total_variables:table.variables,exponent:N,residuals:table.residuals.length,monomials:poly.size,coefficient_bits:bits,bytes:body.length};
}

function endpoint(){
 const prod=a=>a.reduce((a,b)=>a*b,1n), primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,37n,41n,2399n,193n,311n,359n],L=prod(primes);
 const kn=74712001n*2n**68n*3n**16n*5n**16n*7n**4n*L**2n*prod(primes.map(p=>p+1n)),kd=1000000n*L;
 if(!(2718n**52n>L*1000n**52n&&30n**96n<29n**97n&&(52n+96n)*32n<96n*52n))throw Error("height majorants");
 const an=8n*kd+52n*kn, bn=300n*an+5000n*kd,P=193n**42n;
 if(!(kn<2n**298n*kd&&bn<2n**312n*kd&&P>2n**318n&&P**126n*kd**128n>bn**128n*10n**65n))throw Error("Pell discrepancy endpoint");
 // On the reciprocal boundary all M_i=1, B^2<300A+5000.
 if(!(P**2n*kd>bn))throw Error("boundary height");
 // I!=0: B^(63/64)<2^314 exp((65/64)h(gamma)).
 // Thus log B < 320 + (65/63)h(gamma) < 2^274 M(1+log M).
 if(!(314n*64n<320n*63n&&320n*63n+65n*2n**273n<63n*2n**274n&&P>2n**277n))throw Error("input discrepancy endpoint");
 for(let i=0;i<=6;i++)for(let sg of [-1n,1n]){let w=sg*5n**BigInt(i);for(let q of [-1n,-2n])if((w-25n)**3n-16n*q*w*(w-16n)===0n)throw Error("exceptional cubic")}
 return "PASS: exact endpoint N=82, both discrepancies and both forbidden inner cubics";
}
const parent=JSON.parse(fs.readFileSync(path.join(HERE,'../three_label_specified141_20261207/system.json'),'utf8'));
const oldLiteral=serialize(expand(parent,84));
if(oldLiteral!==fs.readFileSync(path.join(HERE,'../three_label_specified141_20261207/expanded-specified.txt'),'utf8')) throw Error('Carbon fixture mismatch');
console.log(endpoint());
const table=transform(parent),poly=expand(table,82),literal=serialize(poly),stats=statistics(poly,table,82,literal);
const receipt={...stats,sha256_expanded:createHash('sha256').update(literal,'ascii').digest('hex')};
const files={'system.json':JSON.stringify(table)+'\n','expanded-specified.txt':literal,'census.json':JSON.stringify(receipt,null,2)+'\n'};
for(const [name,content] of Object.entries(files)){let p=path.join(HERE,name);if(process.argv.includes('--refresh'))fs.writeFileSync(p,content);else if(fs.readFileSync(p,'utf8')!==content)throw Error('mismatch: '+name)}
console.log(JSON.stringify(receipt));
