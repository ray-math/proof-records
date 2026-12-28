import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row882 : Erdos1011Row := ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row883 : Erdos1011Row := ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row887 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row889 : Erdos1011Row := ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row890 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row893 : Erdos1011Row := ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row894 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row898 : Erdos1011Row := ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row900 : Erdos1011Row := ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row901 : Erdos1011Row := ⟨[(58, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row907 : Erdos1011Row := ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row909 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk28 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row882,n41SharedS10A5L5R253J101T3Kind0Row883,n41SharedS10A5L5R253J101T3Kind0Row887,n41SharedS10A5L5R253J101T3Kind0Row889,n41SharedS10A5L5R253J101T3Kind0Row890,n41SharedS10A5L5R253J101T3Kind0Row893,n41SharedS10A5L5R253J101T3Kind0Row894,n41SharedS10A5L5R253J101T3Kind0Row898,n41SharedS10A5L5R253J101T3Kind0Row900,n41SharedS10A5L5R253J101T3Kind0Row901,n41SharedS10A5L5R253J101T3Kind0Row907,n41SharedS10A5L5R253J101T3Kind0Row909]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk28_eq : n41SharedS10A5L5R253J101T3Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [882, 883, 887, 889, 890, 893, 894, 898, 900, 901, 907, 909] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk28_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk28, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk28_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row882_sub : n41SharedS10A5L5R253J101T3Kind0Row882 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row882_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row883_sub : n41SharedS10A5L5R253J101T3Kind0Row883 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row883_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row887_sub : n41SharedS10A5L5R253J101T3Kind0Row887 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row887_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row889_sub : n41SharedS10A5L5R253J101T3Kind0Row889 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row889_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row890_sub : n41SharedS10A5L5R253J101T3Kind0Row890 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row890_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row893_sub : n41SharedS10A5L5R253J101T3Kind0Row893 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row893_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row894_sub : n41SharedS10A5L5R253J101T3Kind0Row894 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row894_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row898_sub : n41SharedS10A5L5R253J101T3Kind0Row898 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row898_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row900_sub : n41SharedS10A5L5R253J101T3Kind0Row900 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row900_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row901_sub : n41SharedS10A5L5R253J101T3Kind0Row901 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row901_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row907_sub : n41SharedS10A5L5R253J101T3Kind0Row907 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row907_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row909_sub : n41SharedS10A5L5R253J101T3Kind0Row909 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row909_sub
end ProofLab.Erdos1011N41
