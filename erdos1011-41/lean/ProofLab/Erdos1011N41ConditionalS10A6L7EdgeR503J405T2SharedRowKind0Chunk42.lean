import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1307 : Erdos1011Row := ⟨[(58, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1308 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1313 : Erdos1011Row := ⟨[(25, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1317 : Erdos1011Row := ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1318 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1319 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1325 : Erdos1011Row := ⟨[(5, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1329 : Erdos1011Row := ⟨[(25, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1332 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1333 : Erdos1011Row := ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1334 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1335 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1307,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1308,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1313,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1317,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1318,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1319,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1325,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1329,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1332,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1333,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1334,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1335]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1307, 1308, 1313, 1317, 1318, 1319, 1325, 1329, 1332, 1333, 1334, 1335] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1307_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1307 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1307_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1308_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1308 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1308_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1313_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1313 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1313_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1317_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1317 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1317_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1318_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1318 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1318_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1319_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1319 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1319_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1325_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1325 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1325_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1329_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1329 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1329_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1332_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1332 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1332_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1333_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1333 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1333_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1334_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1334 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1334_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1335_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1335 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1335_sub
end ProofLab.Erdos1011N41
