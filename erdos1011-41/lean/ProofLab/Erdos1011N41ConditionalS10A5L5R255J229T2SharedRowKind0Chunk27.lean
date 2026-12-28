import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row932 : Erdos1011Row := ⟨[(552, (1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row935 : Erdos1011Row := ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row937 : Erdos1011Row := ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row938 : Erdos1011Row := ⟨[(78, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row943 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row946 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row948 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row949 : Erdos1011Row := ⟨[(78, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row950 : Erdos1011Row := ⟨[(556, (1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row951 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row952 : Erdos1011Row := ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row953 : Erdos1011Row := ⟨[(38, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row932,n41SharedConditionalS10A5L5R255J229T2Kind0Row935,n41SharedConditionalS10A5L5R255J229T2Kind0Row937,n41SharedConditionalS10A5L5R255J229T2Kind0Row938,n41SharedConditionalS10A5L5R255J229T2Kind0Row943,n41SharedConditionalS10A5L5R255J229T2Kind0Row946,n41SharedConditionalS10A5L5R255J229T2Kind0Row948,n41SharedConditionalS10A5L5R255J229T2Kind0Row949,n41SharedConditionalS10A5L5R255J229T2Kind0Row950,n41SharedConditionalS10A5L5R255J229T2Kind0Row951,n41SharedConditionalS10A5L5R255J229T2Kind0Row952,n41SharedConditionalS10A5L5R255J229T2Kind0Row953]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [932, 935, 937, 938, 943, 946, 948, 949, 950, 951, 952, 953] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row932_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row932 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row932_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row935_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row935 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row935_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row937_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row937 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row937_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row938_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row938 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row938_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row943_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row943 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row943_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row946_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row946 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row946_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row948_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row948 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row948_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row949_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row949 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row949_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row950_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row950 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row950_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row951_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row951 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row951_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row952_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row952 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row952_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row953_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row953 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row953_sub
end ProofLab.Erdos1011N41
