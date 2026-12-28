import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row69 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row72 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row76 : Erdos1011Row := ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row77 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row78 : Erdos1011Row := ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row79 : Erdos1011Row := ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row80 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row81 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row82 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row83 : Erdos1011Row := ⟨[(1828, (1 : Int)), (804, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row84 : Erdos1011Row := ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row85 : Erdos1011Row := ⟨[(1832, (1 : Int)), (808, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row69,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row72,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row76,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row77,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row78,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row79,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row80,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row81,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row82,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row83,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row84,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row85]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 503)) [69, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row69_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row69 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row69_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row72_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row72 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row72_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row76_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row76 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row76_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row77_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row77 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row77_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row78_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row78 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row78_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row79_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row79 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row79_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row80_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row80 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row80_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row81_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row81 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row81_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row82_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row82 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row82_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row83_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row83 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row83_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row84_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row84 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row84_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row85_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row85 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row85_sub
end ProofLab.Erdos1011N41
