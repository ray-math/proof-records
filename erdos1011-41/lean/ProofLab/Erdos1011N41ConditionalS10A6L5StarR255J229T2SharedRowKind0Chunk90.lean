import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2245 : Erdos1011Row := ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2250 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2252 : Erdos1011Row := ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2257 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2258 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2260 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2261 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2262 : Erdos1011Row := ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2263 : Erdos1011Row := ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2266 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2267 : Erdos1011Row := ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2272 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2245,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2250,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2252,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2257,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2258,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2260,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2261,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2262,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2263,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2266,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2267,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2272]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2245, 2250, 2252, 2257, 2258, 2260, 2261, 2262, 2263, 2266, 2267, 2272] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2245_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2245 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2245_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2250_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2250 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2250_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2252_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2252 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2252_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2257_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2257 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2257_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2258_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2258 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2258_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2260_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2260 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2260_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2261_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2261 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2261_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2262_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2262 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2262_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2263_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2263 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2263_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2266_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2266 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2266_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2267_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2267 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2267_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2272_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2272 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2272_sub
end ProofLab.Erdos1011N41
