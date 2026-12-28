import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind1Row82 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row83 : Erdos1011Row := ⟨[(1828, (1 : Int)), (804, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row84 : Erdos1011Row := ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row85 : Erdos1011Row := ⟨[(1832, (1 : Int)), (808, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row86 : Erdos1011Row := ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row87 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row88 : Erdos1011Row := ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row89 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row90 : Erdos1011Row := ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row92 : Erdos1011Row := ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row93 : Erdos1011Row := ⟨[(1894, (1 : Int)), (870, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind1Row95 : Erdos1011Row := ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind1Row82,n41SharedConditionalS10A5L7R503J405T2Kind1Row83,n41SharedConditionalS10A5L7R503J405T2Kind1Row84,n41SharedConditionalS10A5L7R503J405T2Kind1Row85,n41SharedConditionalS10A5L7R503J405T2Kind1Row86,n41SharedConditionalS10A5L7R503J405T2Kind1Row87,n41SharedConditionalS10A5L7R503J405T2Kind1Row88,n41SharedConditionalS10A5L7R503J405T2Kind1Row89,n41SharedConditionalS10A5L7R503J405T2Kind1Row90,n41SharedConditionalS10A5L7R503J405T2Kind1Row92,n41SharedConditionalS10A5L7R503J405T2Kind1Row93,n41SharedConditionalS10A5L7R503J405T2Kind1Row95]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_eq : n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 503)) [82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row82_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row82 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row82_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row83_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row83 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row83_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row84_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row84 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row84_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row85_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row85 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row85_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row86_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row86 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row86_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row87_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row87 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row87_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row88_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row88 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row88_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row89_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row89 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row89_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row90_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row90 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row90_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row92_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row92 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row92_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row93_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row93 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row93_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind1Row95_sub : n41SharedConditionalS10A5L7R503J405T2Kind1Row95 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind1Row95_sub
end ProofLab.Erdos1011N41
