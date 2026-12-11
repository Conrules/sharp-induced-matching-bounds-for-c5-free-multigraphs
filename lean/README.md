# 禁五圈多重图诱导匹配锐界的 Lean 形式化

对应英文论文《Sharp induced matching bounds for C₅-free multigraphs》。使用 Lean 4.33.1 和同版本 Mathlib。

| 论文位置 | 已核验的 Lean 声明 |
| --- | --- |
| 定理 1 的局部界与一般锐界 | `MultiGraph.localBound`、`MultiGraph.mainBound` |
| 定理 1 的取界构造 | `Sharpness.attains_bound` |
| 定理 2 的双向取等分类 | `MultiGraph.equality` |
| 定理 2 的连通差距与删点稳定性 | `MultiGraph.connected_gap`、`MultiGraph.stability` |
| 推论 4 的局部搜索 | `MultiGraph.constructive_local_bound` |
| 定理 6 的支撑度二连通精确界 | `MultiGraph.connected_degree_two` |
| 定理 6 的取界构造 | `WeightedCycle.attains_connected_degree_two_bound`、`WeightedCycle.attains_connected_degree_two_bound_one` |
| 第 6 节的路径公式 | `MultiGraph.inducedMatchingNumber_of_path_order` |

`NoC5` 禁止作为子图出现的普通五圈，包括带弦的五圈。每个无序顶点对的权重是其边重数，顶点对角权重为零。`CopyBridge.lean` 将按支撑边表示的诱导匹配与按标号副本定义的诱导匹配逐一投影和提升，并核验证明中的重数计数。`Contract.lean` 单独给出论文主结论的类型。

连通差距采用等价的整数形式 \(k\le[2+4(s-1)^2]\delta\)。局部搜索核验了三种操作的正确性、终止时满足的边数界，以及至多 \(2q^2\) 步的上界，其中 \(q\) 是支撑边数。二进制输入下单步扫描的位复杂度在论文中论证。

## 核验

在本目录运行 `.\Verify.ps1`。如果已有同版本的 Mathlib 编译缓存，可离线使用 `.\Verify.ps1 -PackageCache <packages目录>`。脚本从源码编译全部模块，随后运行 [Audit.lean](Audit.lean) 检查命题类型与公理依赖。审计只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
