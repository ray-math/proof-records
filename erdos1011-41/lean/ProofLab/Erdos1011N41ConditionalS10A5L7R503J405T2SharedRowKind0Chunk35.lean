import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row923 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row924 : Erdos1011Row := ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row927 : Erdos1011Row := ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row929 : Erdos1011Row := ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row930 : Erdos1011Row := ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row931 : Erdos1011Row := ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row935 : Erdos1011Row := ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row936 : Erdos1011Row := ⟨[(67, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row937 : Erdos1011Row := ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row938 : Erdos1011Row := ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row940 : Erdos1011Row := ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row941 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row923,n41SharedConditionalS10A5L7R503J405T2Kind0Row924,n41SharedConditionalS10A5L7R503J405T2Kind0Row927,n41SharedConditionalS10A5L7R503J405T2Kind0Row929,n41SharedConditionalS10A5L7R503J405T2Kind0Row930,n41SharedConditionalS10A5L7R503J405T2Kind0Row931,n41SharedConditionalS10A5L7R503J405T2Kind0Row935,n41SharedConditionalS10A5L7R503J405T2Kind0Row936,n41SharedConditionalS10A5L7R503J405T2Kind0Row937,n41SharedConditionalS10A5L7R503J405T2Kind0Row938,n41SharedConditionalS10A5L7R503J405T2Kind0Row940,n41SharedConditionalS10A5L7R503J405T2Kind0Row941]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [923, 924, 927, 929, 930, 931, 935, 936, 937, 938, 940, 941] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row923_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row923 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row923_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row924_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row924 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row924_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row927_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row927 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row927_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row929_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row929 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row929_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row930_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row930 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row930_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row931_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row931 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row931_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row935_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row935 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row935_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row936_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row936 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row936_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row937_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row937 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row937_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row938_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row938 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row938_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row940_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row940 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row940_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row941_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row941 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row941_sub
end ProofLab.Erdos1011N41
