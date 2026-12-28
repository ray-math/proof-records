import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row878 : Erdos1011Row := ⟨[(18, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row879 : Erdos1011Row := ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row880 : Erdos1011Row := ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row882 : Erdos1011Row := ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row883 : Erdos1011Row := ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row884 : Erdos1011Row := ⟨[(78, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row886 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row887 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row888 : Erdos1011Row := ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row889 : Erdos1011Row := ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row890 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row893 : Erdos1011Row := ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk35 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row878,n41SharedS10A5L5R127J101T4Kind0Row879,n41SharedS10A5L5R127J101T4Kind0Row880,n41SharedS10A5L5R127J101T4Kind0Row882,n41SharedS10A5L5R127J101T4Kind0Row883,n41SharedS10A5L5R127J101T4Kind0Row884,n41SharedS10A5L5R127J101T4Kind0Row886,n41SharedS10A5L5R127J101T4Kind0Row887,n41SharedS10A5L5R127J101T4Kind0Row888,n41SharedS10A5L5R127J101T4Kind0Row889,n41SharedS10A5L5R127J101T4Kind0Row890,n41SharedS10A5L5R127J101T4Kind0Row893]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk35_eq : n41SharedS10A5L5R127J101T4Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [878, 879, 880, 882, 883, 884, 886, 887, 888, 889, 890, 893] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk35_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk35, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk35_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row878_sub : n41SharedS10A5L5R127J101T4Kind0Row878 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row878_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row879_sub : n41SharedS10A5L5R127J101T4Kind0Row879 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row879_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row880_sub : n41SharedS10A5L5R127J101T4Kind0Row880 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row880_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row882_sub : n41SharedS10A5L5R127J101T4Kind0Row882 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row882_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row883_sub : n41SharedS10A5L5R127J101T4Kind0Row883 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row883_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row884_sub : n41SharedS10A5L5R127J101T4Kind0Row884 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row884_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row886_sub : n41SharedS10A5L5R127J101T4Kind0Row886 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row886_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row887_sub : n41SharedS10A5L5R127J101T4Kind0Row887 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row887_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row888_sub : n41SharedS10A5L5R127J101T4Kind0Row888 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row888_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row889_sub : n41SharedS10A5L5R127J101T4Kind0Row889 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row889_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row890_sub : n41SharedS10A5L5R127J101T4Kind0Row890 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row890_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row893_sub : n41SharedS10A5L5R127J101T4Kind0Row893 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row893_sub
end ProofLab.Erdos1011N41
