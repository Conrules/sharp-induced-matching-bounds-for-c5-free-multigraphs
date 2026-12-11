import C5InducedMatchings

open C5InducedMatchings

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : MultiGraph V)

example : G.LocalBoundStatement := G.localBound
example : G.MainBoundStatement := G.mainBound
example : G.EqualityStatement := G.equality
example : G.StabilityStatement := G.stability
example : G.ConnectedGapStatement := G.connected_gap
example : G.ConnectedDegreeTwoStatement := G.connected_degree_two
end

#print axioms MultiGraph.localBound
#print axioms MultiGraph.mainBound
#print axioms Sharpness.attains_bound
#print axioms MultiGraph.constructive_local_bound
#print axioms MultiGraph.equality
#print axioms MultiGraph.connected_gap
#print axioms MultiGraph.stability
#print axioms MultiGraph.connected_degree_two
#print axioms WeightedCycle.attains_connected_degree_two_bound
#print axioms WeightedCycle.attains_connected_degree_two_bound_one
#print axioms MultiGraph.inducedMatchingNumber_of_path_order
#print axioms MultiGraph.inducedMatchingNumber_eq_copyMatchingNumber
