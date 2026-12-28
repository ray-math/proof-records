import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row946 : Erdos1011Row := ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row948 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row951 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row952 : Erdos1011Row := ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row953 : Erdos1011Row := ⟨[(37, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row954 : Erdos1011Row := ⟨[(38, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row956 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row957 : Erdos1011Row := ⟨[(78, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row960 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row961 : Erdos1011Row := ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row963 : Erdos1011Row := ⟨[(36, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row964 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row946,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row948,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row951,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row952,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row953,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row954,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row956,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row957,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row960,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row961,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row963,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row964]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [946, 948, 951, 952, 953, 954, 956, 957, 960, 961, 963, 964] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row946_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row946 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row946_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row948_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row948 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row948_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row951_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row951 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row951_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row952_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row952 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row952_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row953_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row953 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row953_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row954_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row954 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row954_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row956_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row956 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row956_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row957_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row957 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row957_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row960_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row960 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row960_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row961_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row961 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row961_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row963_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row963 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row963_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row964_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row964 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row964_sub
end ProofLab.Erdos1011N41
