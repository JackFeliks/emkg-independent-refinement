#pragma once
#include <cmath>
#include <algorithm>
#include <vector>
#include <stdexcept>

// Differentiate one three-site contribution. The first reverse sweep gives
// dH, the tangent of that sweep gives its exact Hessian (up to roundoff).
namespace ivjet {
constexpr int W=44, capacity=2048;
struct Entry { int i,j; I v,a,b,aa,ab; }; // no nonzero pure second derivative wrt j
struct Row { I d[W]; };
struct Tape {
    int size;
    Entry m[capacity];
    I bar[capacity];
    Row dot[capacity], dual[capacity];
    void clear(){
        size=1;
        m[0]={0,0,0,0,0,0,0};
    }
    int put(int i,int j,I v,I a,I b,I aa=0,I ab=0){
        if(size>=capacity) throw std::runtime_error("tape too small");
        m[size]={i,j,v,a,b,aa,ab};
        return size++;
    }
    void differentiate(int out,bool second){
        std::fill_n(bar,size,0.);
        bar[out]=1.;
        for(int p=size-1;p>W;--p){
            auto s=m[p];
            bar[s.i]+=s.a*bar[p];
            bar[s.j]+=s.b*bar[p];
        }
        if(!second) return;
        std::fill_n(dot,W+1,Row{});
        for(int i=1;i<=W;++i) dot[i].d[i-1]=1;
        for(int p=W+1;p<size;p++){
            auto s=m[p];
            for(int j=0;j<W;j++)
                dot[p].d[j]=s.a*dot[s.i].d[j]+s.b*dot[s.j].d[j];
        }
        std::fill_n(dual,size,Row{});
        for(int p=size-1;p>W;--p){
            auto s=m[p];
            for(int j=0;j<W;j++){
                dual[s.i].d[j]+=s.a*dual[p].d[j]+bar[p]*(s.aa*dot[s.i].d[j]+s.ab*dot[s.j].d[j]);
                if(s.j) dual[s.j].d[j]+=s.b*dual[p].d[j]+bar[p]*s.ab*dot[s.i].d[j];
            }
        }
    }
};
inline thread_local Tape tape;
struct V {
    int id=0;
    I val() const { return tape.m[id].v; }
    static V leaf(I x){return {tape.put(0,0,x,0,0)};}
};
inline V operator+(V a,V b){
    if(!a.id) return b;
    if(!b.id) return a;
    return {tape.put(a.id,b.id,a.val()+b.val(),1,1)};
}
inline V operator-(V a,V b){
    if(!b.id) return a;
    return {tape.put(a.id,b.id,a.val()-b.val(),1,-1)};
}
inline V operator*(V a,V b){
    if(!a.id||!b.id) return {};
    return {tape.put(a.id,b.id,a.val()*b.val(),b.val(),a.val(),0,1)};
}
inline V operator*(I k,V a){
    if(!a.id||k.zero()) return {};
    return {tape.put(a.id,0,k*a.val(),k,0)};
}
inline V reciprocal(V a){
    I b=1/a.val();
    return {tape.put(a.id,0,b,-b*b,0,2*b*b*b)};
}
inline V root(V a){
    I b=isqrt(a.val());
    return {tape.put(a.id,0,b,0.5/b,0,-0.25/(b*b*b))};
}
inline V sin(V a){return {tape.put(a.id,0,isin(a.val()),icos(a.val()),0,-isin(a.val()))};}
inline V cos(V a){return {tape.put(a.id,0,icos(a.val()),-isin(a.val()),0,-icos(a.val()))};}
inline V sq(V a){return a*a;}
inline V& operator+=(V& a,V b){ return a=a+b; }
} // namespace jet
