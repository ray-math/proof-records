import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2148 : Erdos1011Row := ⟨[(58, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2149 : Erdos1011Row := ⟨[(59, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2150 : Erdos1011Row := ⟨[(68, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2151 : Erdos1011Row := ⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2153 : Erdos1011Row := ⟨[(996, (1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2154 : Erdos1011Row := ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2155 : Erdos1011Row := ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2156 : Erdos1011Row := ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2159 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2160 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2161 : Erdos1011Row := ⟨[(78, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2162 : Erdos1011Row := ⟨[(79, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2148,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2149,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2150,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2151,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2153,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2154,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2155,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2156,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2159,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2160,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2161,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2162]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2148, 2149, 2150, 2151, 2153, 2154, 2155, 2156, 2159, 2160, 2161, 2162] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2148_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2148 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2148_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2149_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2149 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2149_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2150_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2150 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2150_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2151_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2151 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2151_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2153_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2153 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2153_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2154_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2154 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2154_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2155_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2155 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2155_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2156_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2156 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2156_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2159_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2159 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2159_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2160_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2160 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2160_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2161_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2161 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2161_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2162_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2162 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2162_sub
end ProofLab.Erdos1011N41
