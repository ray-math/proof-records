import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1101 : Erdos1011Row := ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1103 : Erdos1011Row := ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1104 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1105 : Erdos1011Row := ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1109 : Erdos1011Row := ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1110 : Erdos1011Row := ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1111 : Erdos1011Row := ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1114 : Erdos1011Row := ⟨[(45, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1115 : Erdos1011Row := ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1116 : Erdos1011Row := ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1117 : Erdos1011Row := ⟨[(48, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1119 : Erdos1011Row := ⟨[(57, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk44 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1101,n41SharedS10A6L5StarR127J101T2Kind0Row1103,n41SharedS10A6L5StarR127J101T2Kind0Row1104,n41SharedS10A6L5StarR127J101T2Kind0Row1105,n41SharedS10A6L5StarR127J101T2Kind0Row1109,n41SharedS10A6L5StarR127J101T2Kind0Row1110,n41SharedS10A6L5StarR127J101T2Kind0Row1111,n41SharedS10A6L5StarR127J101T2Kind0Row1114,n41SharedS10A6L5StarR127J101T2Kind0Row1115,n41SharedS10A6L5StarR127J101T2Kind0Row1116,n41SharedS10A6L5StarR127J101T2Kind0Row1117,n41SharedS10A6L5StarR127J101T2Kind0Row1119]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk44_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1101, 1103, 1104, 1105, 1109, 1110, 1111, 1114, 1115, 1116, 1117, 1119] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk44, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk44_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1101_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1101 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1101_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1103_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1103 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1103_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1104_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1104 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1104_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1105_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1105 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1105_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1109_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1109 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1109_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1110_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1110 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1110_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1111_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1111 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1111_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1114_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1114 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1114_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1115_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1115 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1115_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1116_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1116 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1116_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1117_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1117 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1117_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1119_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1119 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1119_sub
end ProofLab.Erdos1011N41
