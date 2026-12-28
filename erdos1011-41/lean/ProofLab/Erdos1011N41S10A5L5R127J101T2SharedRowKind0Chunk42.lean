import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1163 : Erdos1011Row := ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1164 : Erdos1011Row := ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1165 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1166 : Erdos1011Row := ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1167 : Erdos1011Row := ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1170 : Erdos1011Row := ⟨[(29, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1171 : Erdos1011Row := ⟨[(69, (1 : Int)), (680, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1175 : Erdos1011Row := ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1177 : Erdos1011Row := ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1178 : Erdos1011Row := ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1179 : Erdos1011Row := ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1180 : Erdos1011Row := ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1163,n41SharedS10A5L5R127J101T2Kind0Row1164,n41SharedS10A5L5R127J101T2Kind0Row1165,n41SharedS10A5L5R127J101T2Kind0Row1166,n41SharedS10A5L5R127J101T2Kind0Row1167,n41SharedS10A5L5R127J101T2Kind0Row1170,n41SharedS10A5L5R127J101T2Kind0Row1171,n41SharedS10A5L5R127J101T2Kind0Row1175,n41SharedS10A5L5R127J101T2Kind0Row1177,n41SharedS10A5L5R127J101T2Kind0Row1178,n41SharedS10A5L5R127J101T2Kind0Row1179,n41SharedS10A5L5R127J101T2Kind0Row1180]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk42_eq : n41SharedS10A5L5R127J101T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1163, 1164, 1165, 1166, 1167, 1170, 1171, 1175, 1177, 1178, 1179, 1180] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk42, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1163_sub : n41SharedS10A5L5R127J101T2Kind0Row1163 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1163_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1164_sub : n41SharedS10A5L5R127J101T2Kind0Row1164 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1164_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1165_sub : n41SharedS10A5L5R127J101T2Kind0Row1165 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1165_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1166_sub : n41SharedS10A5L5R127J101T2Kind0Row1166 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1166_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1167_sub : n41SharedS10A5L5R127J101T2Kind0Row1167 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1167_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1170_sub : n41SharedS10A5L5R127J101T2Kind0Row1170 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1170_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1171_sub : n41SharedS10A5L5R127J101T2Kind0Row1171 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1171_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1175_sub : n41SharedS10A5L5R127J101T2Kind0Row1175 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1175_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1177_sub : n41SharedS10A5L5R127J101T2Kind0Row1177 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1177_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1178_sub : n41SharedS10A5L5R127J101T2Kind0Row1178 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1178_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1179_sub : n41SharedS10A5L5R127J101T2Kind0Row1179 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1179_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1180_sub : n41SharedS10A5L5R127J101T2Kind0Row1180 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1180_sub
end ProofLab.Erdos1011N41
