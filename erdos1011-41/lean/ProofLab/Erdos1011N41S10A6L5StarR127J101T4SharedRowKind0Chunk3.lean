import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row104 : Erdos1011Row := ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row114 : Erdos1011Row := ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row115 : Erdos1011Row := ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row85,n41SharedS10A6L5StarR127J101T4Kind0Row86,n41SharedS10A6L5StarR127J101T4Kind0Row93,n41SharedS10A6L5StarR127J101T4Kind0Row96,n41SharedS10A6L5StarR127J101T4Kind0Row101,n41SharedS10A6L5StarR127J101T4Kind0Row103,n41SharedS10A6L5StarR127J101T4Kind0Row104,n41SharedS10A6L5StarR127J101T4Kind0Row105,n41SharedS10A6L5StarR127J101T4Kind0Row106,n41SharedS10A6L5StarR127J101T4Kind0Row113,n41SharedS10A6L5StarR127J101T4Kind0Row114,n41SharedS10A6L5StarR127J101T4Kind0Row115]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk3_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [85, 86, 93, 96, 101, 103, 104, 105, 106, 113, 114, 115] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk3, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row85_sub : n41SharedS10A6L5StarR127J101T4Kind0Row85 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row85_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row86_sub : n41SharedS10A6L5StarR127J101T4Kind0Row86 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row86_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row93_sub : n41SharedS10A6L5StarR127J101T4Kind0Row93 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row93_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row96_sub : n41SharedS10A6L5StarR127J101T4Kind0Row96 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row96_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row101_sub : n41SharedS10A6L5StarR127J101T4Kind0Row101 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row101_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row103_sub : n41SharedS10A6L5StarR127J101T4Kind0Row103 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row103_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row104_sub : n41SharedS10A6L5StarR127J101T4Kind0Row104 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row104_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row105_sub : n41SharedS10A6L5StarR127J101T4Kind0Row105 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row105_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row106_sub : n41SharedS10A6L5StarR127J101T4Kind0Row106 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row106_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row113_sub : n41SharedS10A6L5StarR127J101T4Kind0Row113 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row113_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row114_sub : n41SharedS10A6L5StarR127J101T4Kind0Row114 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row114_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row115_sub : n41SharedS10A6L5StarR127J101T4Kind0Row115 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row115_sub
end ProofLab.Erdos1011N41
