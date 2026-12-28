import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row955 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row956 : Erdos1011Row := ⟨[(78, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row958 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row961 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row962 : Erdos1011Row := ⟨[(36, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row966 : Erdos1011Row := ⟨[(68, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row967 : Erdos1011Row := ⟨[(78, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row971 : Erdos1011Row := ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row972 : Erdos1011Row := ⟨[(18, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row977 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row978 : Erdos1011Row := ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row955,n41SharedConditionalS10A5L5R255J229T2Kind0Row956,n41SharedConditionalS10A5L5R255J229T2Kind0Row958,n41SharedConditionalS10A5L5R255J229T2Kind0Row961,n41SharedConditionalS10A5L5R255J229T2Kind0Row962,n41SharedConditionalS10A5L5R255J229T2Kind0Row966,n41SharedConditionalS10A5L5R255J229T2Kind0Row967,n41SharedConditionalS10A5L5R255J229T2Kind0Row970,n41SharedConditionalS10A5L5R255J229T2Kind0Row971,n41SharedConditionalS10A5L5R255J229T2Kind0Row972,n41SharedConditionalS10A5L5R255J229T2Kind0Row977,n41SharedConditionalS10A5L5R255J229T2Kind0Row978]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [955, 956, 958, 961, 962, 966, 967, 970, 971, 972, 977, 978] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row955_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row955 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row955_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row956_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row956 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row956_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row958_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row958 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row958_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row961_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row961 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row961_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row962_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row962 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row962_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row966_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row966 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row966_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row967_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row967 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row967_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row970_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row970 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row970_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row971_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row971 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row971_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row972_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row972 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row972_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row977_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row977 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row977_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row978_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row978 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row978_sub
end ProofLab.Erdos1011N41
