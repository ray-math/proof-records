import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row879 : Erdos1011Row := ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row880 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row883 : Erdos1011Row := ⟨[(14, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row884 : Erdos1011Row := ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row887 : Erdos1011Row := ⟨[(45, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row888 : Erdos1011Row := ⟨[(47, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row889 : Erdos1011Row := ⟨[(48, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row890 : Erdos1011Row := ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row896 : Erdos1011Row := ⟨[(27, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row897 : Erdos1011Row := ⟨[(28, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row898 : Erdos1011Row := ⟨[(45, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row899 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk34 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row879,n41SharedS10A6L5StarR127J101T3Kind0Row880,n41SharedS10A6L5StarR127J101T3Kind0Row883,n41SharedS10A6L5StarR127J101T3Kind0Row884,n41SharedS10A6L5StarR127J101T3Kind0Row887,n41SharedS10A6L5StarR127J101T3Kind0Row888,n41SharedS10A6L5StarR127J101T3Kind0Row889,n41SharedS10A6L5StarR127J101T3Kind0Row890,n41SharedS10A6L5StarR127J101T3Kind0Row896,n41SharedS10A6L5StarR127J101T3Kind0Row897,n41SharedS10A6L5StarR127J101T3Kind0Row898,n41SharedS10A6L5StarR127J101T3Kind0Row899]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk34_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [879, 880, 883, 884, 887, 888, 889, 890, 896, 897, 898, 899] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk34, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk34_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row879_sub : n41SharedS10A6L5StarR127J101T3Kind0Row879 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row879_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row880_sub : n41SharedS10A6L5StarR127J101T3Kind0Row880 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row880_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row883_sub : n41SharedS10A6L5StarR127J101T3Kind0Row883 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row883_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row884_sub : n41SharedS10A6L5StarR127J101T3Kind0Row884 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row884_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row887_sub : n41SharedS10A6L5StarR127J101T3Kind0Row887 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row887_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row888_sub : n41SharedS10A6L5StarR127J101T3Kind0Row888 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row888_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row889_sub : n41SharedS10A6L5StarR127J101T3Kind0Row889 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row889_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row890_sub : n41SharedS10A6L5StarR127J101T3Kind0Row890 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row890_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row896_sub : n41SharedS10A6L5StarR127J101T3Kind0Row896 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row896_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row897_sub : n41SharedS10A6L5StarR127J101T3Kind0Row897 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row897_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row898_sub : n41SharedS10A6L5StarR127J101T3Kind0Row898 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row898_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row899_sub : n41SharedS10A6L5StarR127J101T3Kind0Row899 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row899_sub
end ProofLab.Erdos1011N41
