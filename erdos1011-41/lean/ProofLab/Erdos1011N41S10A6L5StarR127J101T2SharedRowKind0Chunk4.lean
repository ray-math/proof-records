import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row94 : Erdos1011Row := ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row104 : Erdos1011Row := ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row108 : Erdos1011Row := ⟨[(47, (1 : Int)), (49, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row120 : Erdos1011Row := ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk4 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row93,n41SharedS10A6L5StarR127J101T2Kind0Row94,n41SharedS10A6L5StarR127J101T2Kind0Row95,n41SharedS10A6L5StarR127J101T2Kind0Row96,n41SharedS10A6L5StarR127J101T2Kind0Row101,n41SharedS10A6L5StarR127J101T2Kind0Row102,n41SharedS10A6L5StarR127J101T2Kind0Row103,n41SharedS10A6L5StarR127J101T2Kind0Row104,n41SharedS10A6L5StarR127J101T2Kind0Row105,n41SharedS10A6L5StarR127J101T2Kind0Row106,n41SharedS10A6L5StarR127J101T2Kind0Row108,n41SharedS10A6L5StarR127J101T2Kind0Row120]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk4_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [93, 94, 95, 96, 101, 102, 103, 104, 105, 106, 108, 120] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk4, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row93_sub : n41SharedS10A6L5StarR127J101T2Kind0Row93 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row93_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row94_sub : n41SharedS10A6L5StarR127J101T2Kind0Row94 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row94_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row95_sub : n41SharedS10A6L5StarR127J101T2Kind0Row95 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row95_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row96_sub : n41SharedS10A6L5StarR127J101T2Kind0Row96 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row96_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row101_sub : n41SharedS10A6L5StarR127J101T2Kind0Row101 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row101_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row102_sub : n41SharedS10A6L5StarR127J101T2Kind0Row102 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row102_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row103_sub : n41SharedS10A6L5StarR127J101T2Kind0Row103 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row103_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row104_sub : n41SharedS10A6L5StarR127J101T2Kind0Row104 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row104_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row105_sub : n41SharedS10A6L5StarR127J101T2Kind0Row105 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row105_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row106_sub : n41SharedS10A6L5StarR127J101T2Kind0Row106 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row106_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row108_sub : n41SharedS10A6L5StarR127J101T2Kind0Row108 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row108_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row120_sub : n41SharedS10A6L5StarR127J101T2Kind0Row120 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row120_sub
end ProofLab.Erdos1011N41
