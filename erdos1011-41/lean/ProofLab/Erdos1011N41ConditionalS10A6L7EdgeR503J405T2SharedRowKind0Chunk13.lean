import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row463 : Erdos1011Row := ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row478 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row479 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row480 : Erdos1011Row := ⟨[(18, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row492 : Erdos1011Row := ⟨[(2, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row493 : Erdos1011Row := ⟨[(4, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row494 : Erdos1011Row := ⟨[(7, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row495 : Erdos1011Row := ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row496 : Erdos1011Row := ⟨[(24, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row497 : Erdos1011Row := ⟨[(27, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row498 : Erdos1011Row := ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row499 : Erdos1011Row := ⟨[(47, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row463,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row478,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row479,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row480,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row492,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row493,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row494,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row495,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row496,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row497,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row498,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row499]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [463, 478, 479, 480, 492, 493, 494, 495, 496, 497, 498, 499] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row463_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row463 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row463_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row478_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row478 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row478_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row479_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row479 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row479_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row480_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row480 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row480_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row492_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row492 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row492_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row493_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row493 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row493_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row494_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row494 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row494_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row495_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row495 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row495_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row496_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row496 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row496_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row497_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row497 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row497_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row498_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row498 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row498_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row499_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row499 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row499_sub
end ProofLab.Erdos1011N41
