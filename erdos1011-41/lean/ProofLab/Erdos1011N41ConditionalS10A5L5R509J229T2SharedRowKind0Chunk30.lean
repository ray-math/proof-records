import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row948 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row949 : Erdos1011Row := ⟨[(78, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row950 : Erdos1011Row := ⟨[(556, (1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row951 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row952 : Erdos1011Row := ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row955 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row956 : Erdos1011Row := ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row961 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row962 : Erdos1011Row := ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row966 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row967 : Erdos1011Row := ⟨[(78, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row971 : Erdos1011Row := ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row948,n41SharedConditionalS10A5L5R509J229T2Kind0Row949,n41SharedConditionalS10A5L5R509J229T2Kind0Row950,n41SharedConditionalS10A5L5R509J229T2Kind0Row951,n41SharedConditionalS10A5L5R509J229T2Kind0Row952,n41SharedConditionalS10A5L5R509J229T2Kind0Row955,n41SharedConditionalS10A5L5R509J229T2Kind0Row956,n41SharedConditionalS10A5L5R509J229T2Kind0Row961,n41SharedConditionalS10A5L5R509J229T2Kind0Row962,n41SharedConditionalS10A5L5R509J229T2Kind0Row966,n41SharedConditionalS10A5L5R509J229T2Kind0Row967,n41SharedConditionalS10A5L5R509J229T2Kind0Row971]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [948, 949, 950, 951, 952, 955, 956, 961, 962, 966, 967, 971] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row948_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row948 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row948_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row949_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row949 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row949_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row950_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row950 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row950_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row951_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row951 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row951_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row952_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row952 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row952_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row955_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row955 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row955_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row956_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row956 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row956_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row961_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row961 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row961_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row962_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row962 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row962_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row966_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row966 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row966_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row967_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row967 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row967_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row971_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row971 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row971_sub
end ProofLab.Erdos1011N41
