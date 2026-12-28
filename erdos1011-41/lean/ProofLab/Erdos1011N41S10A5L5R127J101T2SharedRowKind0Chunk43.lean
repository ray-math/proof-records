import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1181 : Erdos1011Row := ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1182 : Erdos1011Row := ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1184 : Erdos1011Row := ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1186 : Erdos1011Row := ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1187 : Erdos1011Row := ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1188 : Erdos1011Row := ⟨[(39, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1189 : Erdos1011Row := ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1192 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1194 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1195 : Erdos1011Row := ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1196 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1197 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk43 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1181,n41SharedS10A5L5R127J101T2Kind0Row1182,n41SharedS10A5L5R127J101T2Kind0Row1184,n41SharedS10A5L5R127J101T2Kind0Row1186,n41SharedS10A5L5R127J101T2Kind0Row1187,n41SharedS10A5L5R127J101T2Kind0Row1188,n41SharedS10A5L5R127J101T2Kind0Row1189,n41SharedS10A5L5R127J101T2Kind0Row1192,n41SharedS10A5L5R127J101T2Kind0Row1194,n41SharedS10A5L5R127J101T2Kind0Row1195,n41SharedS10A5L5R127J101T2Kind0Row1196,n41SharedS10A5L5R127J101T2Kind0Row1197]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk43_eq : n41SharedS10A5L5R127J101T2Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1181, 1182, 1184, 1186, 1187, 1188, 1189, 1192, 1194, 1195, 1196, 1197] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk43_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk43, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk43_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1181_sub : n41SharedS10A5L5R127J101T2Kind0Row1181 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1181_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1182_sub : n41SharedS10A5L5R127J101T2Kind0Row1182 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1182_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1184_sub : n41SharedS10A5L5R127J101T2Kind0Row1184 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1184_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1186_sub : n41SharedS10A5L5R127J101T2Kind0Row1186 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1186_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1187_sub : n41SharedS10A5L5R127J101T2Kind0Row1187 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1187_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1188_sub : n41SharedS10A5L5R127J101T2Kind0Row1188 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1188_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1189_sub : n41SharedS10A5L5R127J101T2Kind0Row1189 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1189_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1192_sub : n41SharedS10A5L5R127J101T2Kind0Row1192 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1192_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1194_sub : n41SharedS10A5L5R127J101T2Kind0Row1194 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1194_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1195_sub : n41SharedS10A5L5R127J101T2Kind0Row1195 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1195_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1196_sub : n41SharedS10A5L5R127J101T2Kind0Row1196 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1196_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1197_sub : n41SharedS10A5L5R127J101T2Kind0Row1197 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1197_sub
end ProofLab.Erdos1011N41
