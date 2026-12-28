import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row913 : Erdos1011Row := ⟨[(78, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row916 : Erdos1011Row := ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row917 : Erdos1011Row := ⟨[(78, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row918 : Erdos1011Row := ⟨[(549, (1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row921 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row923 : Erdos1011Row := ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row924 : Erdos1011Row := ⟨[(78, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row925 : Erdos1011Row := ⟨[(550, (1 : Int)), (16, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row926 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row927 : Erdos1011Row := ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row930 : Erdos1011Row := ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row931 : Erdos1011Row := ⟨[(78, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row913,n41SharedConditionalS10A5L5R255J229T2Kind0Row916,n41SharedConditionalS10A5L5R255J229T2Kind0Row917,n41SharedConditionalS10A5L5R255J229T2Kind0Row918,n41SharedConditionalS10A5L5R255J229T2Kind0Row921,n41SharedConditionalS10A5L5R255J229T2Kind0Row923,n41SharedConditionalS10A5L5R255J229T2Kind0Row924,n41SharedConditionalS10A5L5R255J229T2Kind0Row925,n41SharedConditionalS10A5L5R255J229T2Kind0Row926,n41SharedConditionalS10A5L5R255J229T2Kind0Row927,n41SharedConditionalS10A5L5R255J229T2Kind0Row930,n41SharedConditionalS10A5L5R255J229T2Kind0Row931]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [913, 916, 917, 918, 921, 923, 924, 925, 926, 927, 930, 931] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row913_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row913 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row913_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row916_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row916 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row916_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row917_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row917 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row917_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row918_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row918 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row918_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row921_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row921 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row921_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row923_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row923 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row923_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row924_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row924 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row924_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row925_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row925 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row925_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row926_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row926 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row926_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row927_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row927 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row927_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row930_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row930 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row930_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row931_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row931 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row931_sub
end ProofLab.Erdos1011N41
