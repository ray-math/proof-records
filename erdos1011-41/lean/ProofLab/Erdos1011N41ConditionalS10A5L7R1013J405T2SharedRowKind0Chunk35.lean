import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1016 : Erdos1011Row := ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1017 : Erdos1011Row := ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1021 : Erdos1011Row := ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1023 : Erdos1011Row := ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1024 : Erdos1011Row := ⟨[(89, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1029 : Erdos1011Row := ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1032 : Erdos1011Row := ⟨[(29, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1034 : Erdos1011Row := ⟨[(49, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1037 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1039 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1041 : Erdos1011Row := ⟨[(5, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1043 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1016,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1017,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1021,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1023,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1024,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1029,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1032,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1034,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1037,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1039,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1041,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1043]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1016, 1017, 1021, 1023, 1024, 1029, 1032, 1034, 1037, 1039, 1041, 1043] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1016_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1016 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1016_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1017_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1017 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1017_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1021_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1021 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1021_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1023_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1023 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1023_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1024_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1024 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1024_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1029_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1029 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1029_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1032_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1032 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1032_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1034_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1034 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1034_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1037_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1037 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1037_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1039_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1039 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1039_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1041_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1041 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1041_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1043_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1043 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1043_sub
end ProofLab.Erdos1011N41
