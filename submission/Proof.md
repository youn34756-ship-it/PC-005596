# No reversal for the exact longitudinal BLTP equation

**Proposed solution of [PC-5596](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5596).** For the prescribed field and every $\eta\ge1$, the solution exists uniquely for all future times and has **strictly negative velocity** at every positive time. In fact it tends to $-c$. One can take $\epsilon=1$ in the question. The sign refers to the coordinate directed along the applied force. This conclusion concerns the exact equation specified there. It does not assert physical viability of a negative bare mass.

The motivation is Fig. 4 and the discussion on pp. 13–15 of [McGuigan and Kiessling, arXiv:2506.08799v3](https://arxiv.org/abs/2506.08799). We use neither a truncated force nor a time integration of the trajectory.

## 1. A coordinate for the past light cone

Use $t=\kappa c\,t_{\rm phys}$ and $x(t)=-\kappa q(t_{\rm phys})$. Write $v=x'$, $\gamma=(1-v^2)^{-1/2}$, $p=\gamma v$ and $\alpha=p'$. Extend $x,p,v$ by zero for negative times. With $s<t$ put
$$
 T=t-s,\quad X=x(t)-x(s),\quad D=\sqrt{T^2-X^2}.
$$
The problem's equation, including the sign change in $x$ and the negative bare mass, is
$$
 x'=\frac p{\sqrt{1+p^2}},\qquad
 p'=2\eta\left(\frac1{10}+G(t)\right),\qquad
 G(t)=\int_{-\infty}^t K(D)(X-Tv(s))\,ds,\qquad
 K(z)=J_2(z)/z^2. \tag{1}
$$
Take the continuous value at zero. In particular $p'(0+)=\eta/5$.

For any finite observation time $t$, $|v|$ is bounded strictly below one on the history. The variable $D$ runs from zero to infinity as $s$ decreases from $t$ to $-\infty$. Indeed $D_s=-(T-Xv(s))/D<0$. Introduce
$$
 w(D)=\gamma(s)(X-Tv(s)),\qquad
 R(D)=\frac{w(D)}{\sqrt{D^2+w(D)^2}}=\frac{X-Tv(s)}{T-Xv(s)}.
$$
The second equality follows by squaring the positive denominator. Hence
$$
 G(t)=\int_0^\infty D K(D)R(D)\,dD. \tag{2}
$$
Let $d=\sqrt{t^2-x(t)^2}$ be the distance to the release event. The central observation is
$$
 w(0)=0,\quad w'(D)=D\alpha(s)\quad(0<D<d),\qquad
 w(D)=x(t)\quad(D\ge d). \tag{3}
$$
In fact $w=\sqrt{1+p(s)^2}X-Tp(s)$, so $w_s=-\alpha(s)(T-Xv(s))$. This cancellation makes the lower estimate independent of the current speed. All the functions are continuous across $d$ except possibly derivatives. When differentiating in $D$, observation time stays fixed.

## 2. Two bounds for the kernel

Define $P(z)=J_1(z)/z$. The regular Bessel recurrences are
$$
 P(0)=1/2,\quad K(0)=1/8,\qquad P'=-zK,\quad zK'=P-4K.
$$
They follow by termwise differentiation of the convergent integer-order Bessel series. We will use
$$
 K\ge0\quad(0\le z\le5),\qquad
 \int_0^5 z^2 K(z)\,dz> 63/50,\qquad
 |P(z)|\le B(z):=\frac{9}{25z}\quad(z\ge5). \tag{4}
$$

For a rational check, let $P_j,K_j$ be the truncations through degree $2j$,
$$
 S_{\nu,j}(z)=\sum_{i=0}^j\frac{(-1)^i z^{2i}}{2^{\nu+2i}i!(i+\nu)!},\quad P_j=S_{1,j},\quad K_j=S_{2,j}.
$$
The derivative of $P^2+(zK)^2$ is $-6zK^2$. Thus $P\le P_0$. Since $(z^4 K)'=z^3P$ and $(z^4 K_j)'=z^3 P_j$, an upper or lower bound on $P$ by $P_j$ gives the same bound on $K$ by $K_j$. Since $P'=-zK$ and $P_{j+1}'=-zK_j$, the next comparison reverses direction. Induction gives
$$
 K_5\le K\le K_6,\qquad P_7\le P\le P_6.
$$
The coefficients of $K_5$ as a polynomial in $25-z^2$ are positive. Direct rational integration gives $\int_0^5 z^2 K_5(z)\,dz>63/50$. At $5$ these comparisons give $-0.066\le P(5)\le0$, $0\le K(5)\le0.002$.

For the tail let $Y=zP$, $V=Y'=P-z^2K$ and $A=1-z^{-2}$. The equation $V'=-V/z-AY$ gives
$$
 (Y^2+V^2/A)'=-\frac{2V^2}{z A}-\frac{2V^2}{z^3 A^2}\le0
$$
on $z\ge5$. The energy at 5 is at most $(0.33)^2+(0.116)^2/(24/25)<(9/25)^2$, proving (4).

## 3. A strict bootstrap

Suppose $\alpha\ge1/10$ prior to the observation time. Then $w$ is nonnegative, nondecreasing and constant from $d$ onward. At each differentiability point $D>0$,
$$
 0\le R\le1,\qquad R'=\frac{D^2 w'-Dw}{(D^2+w^2)^{3/2}}
 \ \ge-\frac{R(1-R^2)}{D}.
$$
Let $I(z)=\int_0^z D K(D)R(D)\,dD$. For $z\ge5$,
$$
 (I+(P+B)R)'=(P+B)R'-BR/z
 \ge -\frac{B}{z}(3R-2R^3)
 \ge -\frac32\frac{B}{z}.
$$
Indeed $3R-2R^3$ has maximum $\sqrt2$ on $[0,1]$. The inequality integrates across the single possible corner at $d$ by continuity. As $z\to\infty$ the boundary products tend to zero and the integral converges, since $w$ is eventually constant and the energy bound gives $K=(P-V)/z^2=O(z^{-2})$, while $R=O(z^{-1})$. Therefore $G\ge I(5)-\tfrac32 B(5)$.

If $w(5)\ge5/4$, we have $w(D)\ge D^2/20$ throughout $[0,5]$. This follows by integrating (3) before $d$, and by constancy after $d$. Thus $R(D)\ge D/\sqrt{400+D^2}\ge D/21$. By (4),
$$
 G\ge\frac1{21}\int_0^5 D^2 K(D)\,dD-\frac{27}{250}
 >\frac{3}{50}-\frac{27}{250}=-\frac6{125}.
$$

If $w(5)<5/4$, we must have $d<5$. Now $R(5)\le1/4$ and $R'\le0$ on the entire tail. There $(I+(P-B)R)'=(P-B)R'+BR/z\ge0$. Since $I(5)\ge0$, this yields
$$
 G\ge I(5)-2 B(5)R(5)\ge-\frac9{250}.
$$

In either case $\alpha(t)\ge 2\eta(1/10-6/125)\ge13/125>1/10$. A first contact with $1/10$ is impossible because $\alpha$ is continuous for future times and starts at $\eta/5$. Consequently $p(t)\ge t/10$ throughout existence, giving the asserted sign and, once global existence is known, the limit.

## 4. Global existence and uniqueness

Here are the analytic details that justify the bootstrap on arbitrary finite time intervals. In fact one can work directly with a globally Lipschitz Volterra operator on each finite time horizon. This avoids any assumption of a uniform gap from light speed as time grows.

Fix $H>0$. Take continuous $p$ on $[0,H]$ with $p(0)=0$, extended by zero on the past. Define $v=p/\sqrt{1+p^2}$ and $x$ by integration from zero. Let $G[p]$ denote the rightmost integral of (1) in the lag variable $T\in[0,\infty)$, so $s=t-T$. With a second input $\tilde p$ and $\delta_t=\sup_{[0,t]}|p-\tilde p|$, we have
$$
 |v(s)-\tilde v(s)|\le\delta_t,\qquad
 |X|,|\tilde X|\le\min(T,H),\qquad
 |X-\tilde X|\le\min(T,H)\delta_t .
$$
The first bound uses the derivative $(1+p^2)^{-3/2}$. For $T\le 2H+1$, the function $u\mapsto K(\sqrt u)$ and its derivative are bounded on $[0,(2H+1)^2]$ by the entire power series in $u$. Since $|D^2-\tilde D^2|\le 2T^2\delta_t$, $|X-Tv(s)|\le 2T$ and its change is at most $2T\delta_t$, the integrand is bounded by $C_H T$ and its change by $C_H T\delta_t$.

For $T>2H+1$ we have $v(s)=0$, $X=x(t)$ and $D,\tilde D\ge\sqrt3\,T/2$. The energy estimate in §2 bounds both $V$ and $Y$ for $z\ge 5$. Hence $K=(P-V)/z^2$ and $K'=(P-4K)/z$ are both $O(z^{-2})$ there, and the bounds extend to $z\ge\sqrt3/2$ by continuity. Also
$$
 |D-\tilde D|\le \frac{2H^2\delta_t}{\sqrt3\,T}.
$$
Thus the integrand and its change are bounded by $C_H/T^2$ and $C_H\delta_t/T^2$ respectively. Constants here may increase between estimates and are independent of the input momenta.

These integrable majorants and continuity in $t$ give $G[p]\in C[0,H]$ by dominated convergence, with $G[p](0)=0$, and
$$
 |G[p](t)-G[\tilde p](t)|\le L_H\delta_t .
$$
On the closed subspace with $p(0)=0$ take the equivalent complete norm $\|p\|_\lambda=\sup_{[0,H]}e^{-\lambda t}|p(t)|$. The map
$$
 p\longmapsto\left(t\longmapsto 2\eta\int_0^t(1/10+G[p](r))\,dr\right)
$$
is a contraction for $\lambda>2\eta L_H$, since $\delta_r\le e^{\lambda r}\|p-\tilde p\|_\lambda$ gives Lipschitz factor at most $2\eta L_H/\lambda$. Its unique fixed point is continuously differentiable from the right at zero and classically so at positive times. Restriction to any shorter interval gives the same fixed point there by causality and uniqueness. Since $H$ was arbitrary this constructs the unique global trajectory. The velocity in physical units is $-cp(t)/\sqrt{1+p(t)^2}$, strictly negative for $t>0$ and converging to $-c$.

## 5. How the global Lean construction works

The formal proof uses a variant of §4 that gives a single fixed point on the whole time axis. Here are the estimates and the connection between the two formulations.

* In Lean, $S_\nu$ is the convergent series $\lim_{j\to\infty} S_{\nu,j}$. The proof differentiates it on bounded open intervals with a summable factorial majorant. The kernel in the final theorem is the concrete $S_2$. The integral of a continuous function on the positive half-line is specified by its primitive starting at zero and its limit at infinity. The construction uses the actual integral on $(0,\infty)$ and proves the primitive specification. Conversely this specification recovers the integral by the fundamental theorem of calculus.
* For $z\ge0$, the kernel estimates give $|K|(1+z^2)\le10$ and $|P-4K|(1+z^2)\le10 z^2$. Near zero use the first two polynomial comparisons to exploit the cancellation in $P-4K$. For large $z$ use the energy estimate. Thus if $C(1+a^2)\ge10$ and $0\le a\le b$, then $|K(b)-K(a)|\le C(b^2-a^2)$ by differentiating $Cz^2\pm K(z)$.
* At time $t\ge0$, set $\rho(T)=(1+T^2)^{-1}$ and $C=10(1+t^2)\rho(T)$. Since $T^2=D^2+X^2$ and $|X|\le t$, the preceding estimates apply to both histories with this same $C$. In addition $|X-Tv(s)|\le 2t$ with change at most $2t\delta_t$ because the past velocity vanishes when $T\ge t$. The integrand is bounded by $A(t)\rho(T)$ with change at most $A(t)\rho(T)\delta_t$, where $A(t)=10(1+t^2)(2t+4t^3)$. Let $L(t)=A(t)\int_0^\infty\rho(T)dT$. The force is bounded by $L(t)$ and its change by $L(t)\delta_t$.
* Put $W(t)=\exp\int_0^t8\eta(1+L(r))dr$. On the complete space of bounded continuous real functions $z$ on $\mathbb R$, decode $p(t)=W(t)(z(\max(t,0))-z(0))$. Apply the time integral in §4 through $\max(t,0)$, then divide by $W(t)$. The output vanishes for $t\le0$ and is bounded by one, since the unweighted integral's derivative in absolute value is at most $W'$. Two decoded inputs have $\delta_t\le 2W(t)\|z-\tilde z\|_\infty$. The unweighted outputs therefore differ in derivative by at most $4\eta L(t)W(t)\|z-\tilde z\|_\infty\le W'(t)\|z-\tilde z\|_\infty/2$. After integration and division by $W(t)$ this is a contraction with factor $1/2$. At a fixed point the subtraction of $z(0)$ has no effect. Conversely every solution has $|p(t)|\le W(t)$ and gives such a fixed point by division, proving uniqueness.

The intermediate solution theorem uses dimensionless equations (1). The charge, field and mass enter through the prescribed field coefficient and $\eta$. The dimensional reduction uses $D_{\rm phys}=D/\kappa$, $c\,ds_{\rm phys}=ds/\kappa$ and $q(t_{\rm phys})-q(s_{\rm phys})-(t_{\rm phys}-s_{\rm phys})\dot q(s_{\rm phys})=-(X-Tv(s))/\kappa$. Thus the self-force is $+e^2\kappa^2 G$ and the mechanical side is $|m_b|\kappa c^2 p'$. The Lean theorem differentiates the rescaled position $-x(\kappa c\,t_{\rm phys})/\kappa$ and gives the sign and limit in physical units.

## Final Lean theorem

The theorem `BLTP.pc5596_physical` in `Original.lean` uses `MotionLaw` from `Dimensional.lean`. The solution class consists of continuously differentiable trajectories with subluminal velocity, zero past and the pointwise momentum equation at every positive time. The integral is a limit with its lower endpoint tending to negative infinity. The numerator in the history density vanishes at the upper endpoint. The Lean quotient assigns zero there. For earlier times the invariant distance is strictly positive. `Path.history` changes variables on finite intervals before taking the limit. `Solution.restore` proves the physical equation. Conversely `MotionLaw.normalize` reconstructs momentum from velocity and `MotionLaw.reduce` identifies the improper integral and recovers the normalized derivative. Thus uniqueness applies to every trajectory in this class.
