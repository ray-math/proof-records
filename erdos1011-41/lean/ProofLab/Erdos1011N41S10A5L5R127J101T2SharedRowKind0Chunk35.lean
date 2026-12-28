import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1041 : Erdos1011Row := ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1043 : Erdos1011Row := ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1044 : Erdos1011Row := ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1045 : Erdos1011Row := ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1046 : Erdos1011Row := ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1047 : Erdos1011Row := ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1049 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1050 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1051 : Erdos1011Row := ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1052 : Erdos1011Row := ⟨[(38, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1054 : Erdos1011Row := ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1056 : Erdos1011Row := ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk35 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1041,n41SharedS10A5L5R127J101T2Kind0Row1043,n41SharedS10A5L5R127J101T2Kind0Row1044,n41SharedS10A5L5R127J101T2Kind0Row1045,n41SharedS10A5L5R127J101T2Kind0Row1046,n41SharedS10A5L5R127J101T2Kind0Row1047,n41SharedS10A5L5R127J101T2Kind0Row1049,n41SharedS10A5L5R127J101T2Kind0Row1050,n41SharedS10A5L5R127J101T2Kind0Row1051,n41SharedS10A5L5R127J101T2Kind0Row1052,n41SharedS10A5L5R127J101T2Kind0Row1054,n41SharedS10A5L5R127J101T2Kind0Row1056]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk35_eq : n41SharedS10A5L5R127J101T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1041, 1043, 1044, 1045, 1046, 1047, 1049, 1050, 1051, 1052, 1054, 1056] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk35_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk35, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk35_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1041_sub : n41SharedS10A5L5R127J101T2Kind0Row1041 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1041_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1043_sub : n41SharedS10A5L5R127J101T2Kind0Row1043 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1043_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1044_sub : n41SharedS10A5L5R127J101T2Kind0Row1044 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1044_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1045_sub : n41SharedS10A5L5R127J101T2Kind0Row1045 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1045_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1046_sub : n41SharedS10A5L5R127J101T2Kind0Row1046 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1046_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1047_sub : n41SharedS10A5L5R127J101T2Kind0Row1047 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1047_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1049_sub : n41SharedS10A5L5R127J101T2Kind0Row1049 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1049_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1050_sub : n41SharedS10A5L5R127J101T2Kind0Row1050 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1050_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1051_sub : n41SharedS10A5L5R127J101T2Kind0Row1051 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1051_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1052_sub : n41SharedS10A5L5R127J101T2Kind0Row1052 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1052_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1054_sub : n41SharedS10A5L5R127J101T2Kind0Row1054 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1054_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1056_sub : n41SharedS10A5L5R127J101T2Kind0Row1056 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1056_sub
end ProofLab.Erdos1011N41
