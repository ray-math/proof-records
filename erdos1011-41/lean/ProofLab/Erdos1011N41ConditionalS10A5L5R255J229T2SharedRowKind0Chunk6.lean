import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row258 : Erdos1011Row := ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row262 : Erdos1011Row := ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row263 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row264 : Erdos1011Row := ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row265 : Erdos1011Row := ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row268 : Erdos1011Row := ⟨[(45, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row272 : Erdos1011Row := ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row273 : Erdos1011Row := ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row274 : Erdos1011Row := ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row275 : Erdos1011Row := ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row276 : Erdos1011Row := ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row282 : Erdos1011Row := ⟨[(45, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row258,n41SharedConditionalS10A5L5R255J229T2Kind0Row262,n41SharedConditionalS10A5L5R255J229T2Kind0Row263,n41SharedConditionalS10A5L5R255J229T2Kind0Row264,n41SharedConditionalS10A5L5R255J229T2Kind0Row265,n41SharedConditionalS10A5L5R255J229T2Kind0Row268,n41SharedConditionalS10A5L5R255J229T2Kind0Row272,n41SharedConditionalS10A5L5R255J229T2Kind0Row273,n41SharedConditionalS10A5L5R255J229T2Kind0Row274,n41SharedConditionalS10A5L5R255J229T2Kind0Row275,n41SharedConditionalS10A5L5R255J229T2Kind0Row276,n41SharedConditionalS10A5L5R255J229T2Kind0Row282]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [258, 262, 263, 264, 265, 268, 272, 273, 274, 275, 276, 282] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row258_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row258 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row258_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row262_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row262 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row262_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row263_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row263 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row263_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row264_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row264 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row264_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row265_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row265 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row265_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row268_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row268 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row268_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row272_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row272 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row272_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row273_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row273 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row273_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row274_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row274 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row274_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row275_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row275 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row275_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row276_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row276 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row276_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row282_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row282 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row282_sub
end ProofLab.Erdos1011N41
