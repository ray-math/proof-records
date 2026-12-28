import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row414 : Erdos1011Row := ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row415 : Erdos1011Row := ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row416 : Erdos1011Row := ⟨[(18, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row419 : Erdos1011Row := ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row422 : Erdos1011Row := ⟨[(26, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row426 : Erdos1011Row := ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row434 : Erdos1011Row := ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row435 : Erdos1011Row := ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row453 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row456 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row461 : Erdos1011Row := ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row462 : Erdos1011Row := ⟨[(18, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row414,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row415,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row416,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row419,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row422,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row426,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row434,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row435,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row453,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row456,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row461,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row462]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [414, 415, 416, 419, 422, 426, 434, 435, 453, 456, 461, 462] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row414_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row414 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row414_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row415_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row415 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row415_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row416_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row416 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row416_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row419_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row419 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row419_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row422_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row422 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row422_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row426_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row426 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row426_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row434_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row434 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row434_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row435_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row435 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row435_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row453_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row453 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row453_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row456_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row456 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row456_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row461_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row461 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row461_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row462_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row462 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row462_sub
end ProofLab.Erdos1011N41
