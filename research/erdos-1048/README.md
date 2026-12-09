# Erdős #1048: minimum counterexample degrees / 反例的最低次数

For every root-radius bound $r$ in **[1.006565, 1.790976]**, the least possible degree of a monic counterexample is **3**. On **[1.875, 1.92]**, it is **4**. The first interval lies inside the exact range of the family $z^3-r^3$; the second is covered by the single quartic $z^4-(15/8)^4$. The cubic family’s cutoffs do not, by themselves, exclude other cubics outside that range.

见[完整证明说明与区间图](PHASE.md)、[Lean 公理核验记录](phase-lean-check.log)和[复现脚本](verify_phase.py)。下文保留使用同一个三次多项式覆盖较短区间的独立证明。

原题问：若首一复多项式的所有根都满足 \(|z|\le r\)，其中 \(0<r<2\)，那么开集 \(\{z:|P(z)|<1\}\) 是否一定有一个连通分支的直径严格大于 \(2-r\)？一般答案为否，见 [Erdős Problems #1048](https://www.erdosproblems.com/1048) 和[已有 Lean 形式化](https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1048.lean)。

这里验证的是一个更具体的结论：**对区间 \([3/2,8/5]\) 的每一个 \(r\)，构造反例所需的最低次数恰好是 3。** 整个区间可以用同一个有理系数多项式：

\[
P(z)=z^3-\frac18 z-\frac{51}{16}
     =\left(z-\frac32\right)
       \left(\left(z+\frac34\right)^2+\frac{25}{16}\right).
\]

![三次多项式的全部根、子水平集和每个根周围的半径上界；右图放大实根附近。](geometry.svg)

紫色虚线是证明中半径为 \(1/5\) 的圆，绿色是数值绘制的 \(|P(z)|=1\) 等值线。直径结论来自下面的不等式和 Lean 核验，不依赖作图精度。

### 为什么三次够用

三个根为 \(3/2,-3/4+5i/4,-3/4-5i/4\)，模都不超过 \(3/2\)，两两相距至少 \(5/2\)。若 \(|P(z)|<1\)，则到三个根的距离之积小于 1，至少有一个距离 \(u<1\)。另两个距离均至少为 \(5/2-u\)：

1. 若 \(u\ge 1/2\)，三个距离之积至少为 \((1/2)(3/2)^2=9/8\)，矛盾，故 \(u<1/2\)。
2. 此时另两个距离都大于 2，所以 \(u<1/4\)。
3. 此时另两个距离都大于 \(9/4\)。若 \(u\ge1/5\)，乘积至少为 \((1/5)(9/4)^2=81/80\)，仍然矛盾。

因此整个开集落在三个互不相交的半径 \(1/5\) 的开圆盘内。一个连通分支只能在其中一个圆盘内，直径至多 \(2/5\)。对于给定区间，根界满足 \(3/2\le r\)，而直径满足 \(2/5\le 2-r\)；这就反驳了题目要求的严格不等式。

### 为什么一、二次不够

取任意满足根界的首一二次多项式 \(Q(z)=(z-v)(z-w)\)，允许重根。由于 \(|v|,|w|\le 8/5\)，有 \(|v-w|\le16/5\)。若 \(|z-v|<4/15\)，则

\[
|Q(z)|\le |z-v|\bigl(|z-v|+|v-w|\bigr)
       < \frac4{15}\frac{52}{15}=\frac{208}{225}<1.
\]

根 \(v\) 所在的分支包含整个半径 \(4/15\) 的开圆盘，直径至少为 \(8/15>1/2\ge 2-r\)。一次的情形更直接：首一一次多项式的开子水平集就是以其根为圆心的单位开圆盘。

### 复核与送审范围

- [Lean 源码](Cubic1048.lean)：`cubic_expanded` 核对有理系数；`counterexample` 精确匹配上游主断言的类型；`least_degree` 证明上述整个区间上的最低次数。
- [核验输出](lean-check.log)及[版本和文件摘要](verification.json)。在 `google-deepmind/formal-conjectures` 的提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`（Lean 4.33.1）根目录运行以下命令，第二条路径指向本文件夹：

  ```text
  lake build FormalConjectures.ErdosProblems.«1048»
  lake env lean <本文件夹>/Cubic1048.lean
  ```

- Left to Solve 固定目录列有 #1048 的七个变体，没有为这项最低次数结论设立独立提交目标。另交的 [PR #240631](https://github.com/lefttosolve2/open-math-agents/pull/240631) 是目录内 **$X^n$ 的闭单位圆盘直径等于 2** 的短证明，不包含这里的三次或四次结果。
