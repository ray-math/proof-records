import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row88 : Erdos1011Row := ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row94 : Erdos1011Row := ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row97 : Erdos1011Row := ⟨[(37, (1 : Int)), (38, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row100 : Erdos1011Row := ⟨[(46, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row103 : Erdos1011Row := ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row110 : Erdos1011Row := ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row111 : Erdos1011Row := ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row120 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row121 : Erdos1011Row := ⟨[(78, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row122 : Erdos1011Row := ⟨[(79, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row87,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row88,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row94,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row95,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row97,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row100,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row103,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row110,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row111,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row120,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row121,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row122]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [87, 88, 94, 95, 97, 100, 103, 110, 111, 120, 121, 122] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row87_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row87 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row87_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row88_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row88 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row88_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row94_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row94 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row94_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row95_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row95 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row95_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row97_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row97 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row97_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row100_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row100 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row100_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row103_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row103 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row103_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row110_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row110 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row110_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row111_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row111 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row111_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row120_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row120 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row120_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row121_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row121 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row121_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row122_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row122 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row122_sub
end ProofLab.Erdos1011N41
