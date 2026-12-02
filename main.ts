import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
let W=0,L=0,GW=0;
const GLIM=600000;
class B extends Error{}
let F,K,PE,PF,DF,AN;
function line(a,n,c){
  W++;GW++;if(W>L||GW>GLIM)throw new B;
  const k=c.length,m=k+1;
  let un=0;
  for(let i=0;i<n;i++)if(!a[i]){un=1;break;}
  if(!un){
    let j=0,run=0;
    for(let i=0;i<=n;i++){
      if(i<n&&a[i]==1)run++;
      else if(run){if(j>=k||c[j]!=run)return -1;j++;run=0;}
    }
    return j==k?0:-1;
  }
  PE[0]=0;PF[0]=0;
  for(let i=0;i<n;i++){PE[i+1]=PE[i]+(a[i]==2);PF[i+1]=PF[i]+(a[i]==1);}
  F.fill(0,0,(n+1)*m);K.fill(0,0,(n+1)*m);
  F[0]=1;
  for(let p=0;p<n;p++)for(let j=0;j<=k;j++){
    if(!F[p*m+j])continue;
    if(a[p]!=1)F[(p+1)*m+j]=1;
    if(j<k){const l=c[j],e=p+l;
      if(e<=n&&PE[e]-PE[p]==0){if(e==n)F[n*m+j+1]=1;else if(a[e]!=1)F[(e+1)*m+j+1]=1;}
    }
  }
  if(!F[n*m+k])return -1;
  K[n*m+k]=1;
  for(let p=n-1;p>=0;p--)for(let j=k;j>=0;j--){
    let v=0;
    if(a[p]!=1&&K[(p+1)*m+j])v=1;
    if(j<k){const l=c[j],e=p+l;
      if(e<=n&&PE[e]-PE[p]==0){if(e==n){if(j+1==k)v=1;}else if(a[e]!=1&&K[(e+1)*m+j+1])v=1;}
    }
    K[p*m+j]=v;
  }
  DF.fill(0,0,n+1);
  for(let j=0;j<k;j++){const l=c[j];
    for(let s=0;s+l<=n;s++){const e=s+l;
      if(F[s*m+j]&&PE[e]-PE[s]==0&&(e==n?j+1==k:(a[e]!=1&&K[(e+1)*m+j+1]))){DF[s]++;DF[e]--;}
    }
  }
  let ch=0,run=0;
  for(let t=0;t<n;t++){
    run+=DF[t];
    const cf=run>0;
    let ce=0;
    if(a[t]!=1)for(let j=0;j<=k;j++)if(K[(t+1)*m+j]&&(F[t*m+j]||(j>0&&t>=c[j-1]&&F[(t-c[j-1])*m+j-1]&&PE[t]-PE[t-c[j-1]]==0))){ce=1;break;}
    if(!cf&&!ce)return -1;
    if(cf&&!ce&&a[t]!=1){a[t]=1;ch++;}
    else if(!cf&&ce&&a[t]!=2){a[t]=2;ch++;}
  }
  return ch;
}
let DR,DC,NN;
function cntPl(a,n,c,cap){
  GW++;
  const k=c.length,m=k+1;
  PE[0]=0;for(let i=0;i<n;i++)PE[i+1]=PE[i]+(a[i]==2);
  for(let j=0;j<=k;j++)NN[n*m+j]=j==k?1:0;
  for(let p=n-1;p>=0;p--)for(let j=k;j>=0;j--){
    let v=0;
    if(a[p]!=1)v+=NN[(p+1)*m+j];
    if(j<k){const l=c[j],e=p+l;
      if(e<=n&&PE[e]-PE[p]==0){
        if(e==n){if(j+1==k)v+=1;}
        else if(a[e]!=1)v+=NN[(e+1)*m+j+1];
      }
    }
    NN[p*m+j]=v>cap?cap+1:v;
  }
  return NN[0];
}
function enumPl(a,n,c,cap,out){
  const k=c.length,m=k+1;
  const cur=new Int8Array(n);
  (function wk(p,j){
    if(out.length>cap)return;
    if(j==k){for(let i=p;i<n;i++)cur[i]=2;out.push(cur.slice());return;}
    if(p>=n)return;
    if(a[p]!=1&&NN[(p+1)*m+j]>0){cur[p]=2;wk(p+1,j);}
    if(j<k){const l=c[j],e=p+l;
      if(e<=n&&PE[e]-PE[p]==0){
        if(e==n){if(j+1==k){for(let i=p;i<e;i++)cur[i]=1;out.push(cur.slice());}}
        else if(a[e]!=1&&NN[(e+1)*m+j+1]>0){for(let i=p;i<e;i++)cur[i]=1;cur[e]=2;wk(e+1,j+1);}
      }
    }
  })(0,0);
}
function prop(g,wd,ht,rc,cc,sd){
  const dr=DR,dc=DC;
  dr.fill(0,0,ht);dc.fill(0,0,wd);
  if(sd){for(const z of sd){dr[z[0]]=1;dc[z[1]]=1;}}
  else{dr.fill(1,0,ht);dc.fill(1,0,wd);}
  let any=true;
  while(any){any=false;
    for(let r=0;r<ht;r++)if(dr[r]){dr[r]=0;
      for(let i=0;i<wd;i++)AN[i]=g[r*wd+i];
      const s=line(AN,wd,rc[r]);
      if(s<0)return 'x';
      if(s>0){any=true;for(let i=0;i<wd;i++)if(g[r*wd+i]!=AN[i]){g[r*wd+i]=AN[i];dc[i]=1;}}
    }
    for(let c=0;c<wd;c++)if(dc[c]){dc[c]=0;
      for(let i=0;i<ht;i++)AN[i]=g[i*wd+c];
      const s=line(AN,ht,cc[c]);
      if(s<0)return 'x';
      if(s>0){any=true;for(let i=0;i<ht;i++)if(g[i*wd+c]!=AN[i]){g[i*wd+c]=AN[i];dr[i]=1;}}
    }
  }
  for(let i=0;i<g.length;i++)if(!g[i])return 's';
  return 'd';
}
function probe(g,wd,ht,rc,cc,cap){
  for(;;){
    let ch=0;
    for(let x=0;x<g.length;x++){
      if(W>cap)return 's';
      if(g[x])continue;
      const r=(x/wd)|0,c=x%wd;
      const a=g.slice();a[x]=1;const rf=prop(a,wd,ht,rc,cc,[[r,c]]);
      if(rf=='x'){g[x]=2;prop(g,wd,ht,rc,cc,[[r,c]]);ch=1;continue;}
      const b=g.slice();b[x]=2;const re=prop(b,wd,ht,rc,cc,[[r,c]]);
      if(re=='x'){g[x]=1;prop(g,wd,ht,rc,cc,[[r,c]]);ch=1;continue;}
      if(rf=='d'){g.set(a);return 'd';}
      if(re=='d'){g.set(b);return 'd';}
      const sd=[];
      for(let i=0;i<g.length;i++)if(!g[i]&&a[i]&&a[i]==b[i]){g[i]=a[i];sd.push([(i/wd)|0,i%wd]);}
      if(sd.length){prop(g,wd,ht,rc,cc,sd);ch=1;}
    }
    if(!ch)return prop(g,wd,ht,rc,cc);
  }
}
function dfs(g,wd,ht,rc,cc,sd){
  const r=prop(g,wd,ht,rc,cc,sd);
  if(r=='x')return null;
  if(r=='d')return g;
  let bi=-1,bn=1e9,br=0,bc=0,bp=null,bisRow=true;
  for(let y=0;y<ht;y++){
    let u=0,fi=-1;for(let x=0;x<wd;x++)if(!g[y*wd+x]){u++;if(fi<0)fi=y*wd+x;}
    if(u&&u<bn){bn=u;bi=fi;br=y;bc=fi%wd;}
    if(u&&u<=16){
      for(let i=0;i<wd;i++)AN[i]=g[y*wd+i];
      const cn=cntPl(AN,wd,rc[y],16);
      if(cn>1&&cn<17){
        const out=[];enumPl(AN,wd,rc[y],16,out);
        if(!bp||out.length<bp.length){bp=out;bisRow=true;br=y;}
      }
    }
  }
  for(let x=0;x<wd;x++){
    let u=0,fi=-1;for(let y=0;y<ht;y++)if(!g[y*wd+x]){u++;if(fi<0)fi=y*wd+x;}
    if(u&&u<bn){bn=u;bi=fi;br=fi/wd|0;bc=x;}
    if(u&&u<=16){
      for(let i=0;i<ht;i++)AN[i]=g[i*wd+x];
      const cn=cntPl(AN,ht,cc[x],16);
      if(cn>1&&cn<17){
        const out=[];enumPl(AN,ht,cc[x],16,out);
        if(!bp||out.length<bp.length){bp=out;bisRow=false;bc=x;}
      }
    }
  }
  if(bp){
    const sd2=[];
    if(bisRow){for(let i=0;i<wd;i++)sd2.push([br,i]);}
    else{for(let i=0;i<ht;i++)sd2.push([i,bc]);}
    for(const pl of bp){
      const a=g.slice();
      if(bisRow)for(let i=0;i<wd;i++)a[br*wd+i]=pl[i];
      else for(let i=0;i<ht;i++)a[i*wd+bc]=pl[i];
      const s=dfs(a,wd,ht,rc,cc,sd2);
      if(s)return s;
    }
    return null;
  }
  for(const v of[1,2]){
    const a=g.slice();a[bi]=v;
    const s=dfs(a,wd,ht,rc,cc,[[br,bc]]);
    if(s)return s;
  }
  return null;
}
const P=[];
for(const id of readdirSync(I).sort()){
  const ls=readFileSync(join(I,id,'puzzle.txt'),'utf8').trim().split('\n');
  const[wd,ht]=ls[0].trim().split(/\s+/).map(Number);
  const rc=[],cc=[];
  for(let r=0;r<ht;r++)rc.push(ls[1+r].trim()==='0'?[]:ls[1+r].trim().split(/\s+/).map(Number));
  for(let c=0;c<wd;c++)cc.push(ls[1+ht+c].trim()==='0'?[]:ls[1+ht+c].trim().split(/\s+/).map(Number));
  P.push({id,wd,ht,rc,cc});
}
P.sort((a,b)=>a.wd*a.ht-b.wd*b.ht);
const q=Math.max(...P.map(p=>Math.max(p.wd,p.ht)));
const qk=Math.max(...P.flatMap(p=>[...p.rc,...p.cc].map(c=>c.length)));
F=new Uint8Array((q+1)*(qk+1));K=new Uint8Array((q+1)*(qk+1));
PE=new Int32Array(q+1);PF=new Int32Array(q+1);DF=new Int32Array(q+1);AN=new Int8Array(q);
DR=new Uint8Array(q);DC=new Uint8Array(q);NN=new Int32Array((q+1)*(qk+1));
for(const p of P){
  W=0;L=15000+40*p.wd*p.ht;
  const g=new Int8Array(p.wd*p.ht);
  try{
    let r=prop(g,p.wd,p.ht,p.rc,p.cc);
    if(r!='d')r=probe(g,p.wd,p.ht,p.rc,p.cc,L*0.85);
    if(r!='d'){const s=dfs(g,p.wd,p.ht,p.rc,p.cc);if(s)g.set(s);}
  }catch(e){if(!(e instanceof B))throw e;}
  const o=[];
  for(let y=0;y<p.ht;y++){let s='';for(let x=0;x<p.wd;x++)s+=g[y*p.wd+x]==1?'#':'.';o.push(s);}
  mkdirSync(join(O,p.id),{recursive:true});
  writeFileSync(join(O,p.id,'solution.txt'),o.join('\n')+'\n');
}
