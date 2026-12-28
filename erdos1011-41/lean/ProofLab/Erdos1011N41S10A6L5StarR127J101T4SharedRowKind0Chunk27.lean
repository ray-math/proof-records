import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1115 : Erdos1011Row := ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1130 : Erdos1011Row := ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1131 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1135 : Erdos1011Row := ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1149 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1150 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1154 : Erdos1011Row := ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1155 : Erdos1011Row := ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1164 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1169 : Erdos1011Row := ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1175 : Erdos1011Row := ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1178 : Erdos1011Row := ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1115,n41SharedS10A6L5StarR127J101T4Kind0Row1130,n41SharedS10A6L5StarR127J101T4Kind0Row1131,n41SharedS10A6L5StarR127J101T4Kind0Row1135,n41SharedS10A6L5StarR127J101T4Kind0Row1149,n41SharedS10A6L5StarR127J101T4Kind0Row1150,n41SharedS10A6L5StarR127J101T4Kind0Row1154,n41SharedS10A6L5StarR127J101T4Kind0Row1155,n41SharedS10A6L5StarR127J101T4Kind0Row1164,n41SharedS10A6L5StarR127J101T4Kind0Row1169,n41SharedS10A6L5StarR127J101T4Kind0Row1175,n41SharedS10A6L5StarR127J101T4Kind0Row1178]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk27_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1115, 1130, 1131, 1135, 1149, 1150, 1154, 1155, 1164, 1169, 1175, 1178] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk27, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1115_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1115 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1115_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1130_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1130_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1131_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1131 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1131_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1135_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1135 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1135_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1149_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1149 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1149_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1150_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1150 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1150_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1154_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1154 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1154_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1155_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1155 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1155_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1164_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1164 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1164_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1169_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1169 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1169_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1175_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1175 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1175_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1178_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1178 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1178_sub
end ProofLab.Erdos1011N41
