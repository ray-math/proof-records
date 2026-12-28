import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row21 : Erdos1011Row := ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row22 : Erdos1011Row := ⟨[(1422, (1 : Int)), (398, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row23 : Erdos1011Row := ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row24 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row26 : Erdos1011Row := ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row27 : Erdos1011Row := ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row28 : Erdos1011Row := ⟨[(1548, (1 : Int)), (524, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row29 : Erdos1011Row := ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row30 : Erdos1011Row := ⟨[(1550, (1 : Int)), (526, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row31 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row32 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row39 : Erdos1011Row := ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row21,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row22,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row23,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row24,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row26,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row27,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row28,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row29,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row30,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row31,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row32,n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row39]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 7 503 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 503)) [21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 39] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row21_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row21 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row21_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row22_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row22 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row22_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row23_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row23 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row23_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row24_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row24 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row24_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row26_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row26 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row26_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row27_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row27 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row27_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row28_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row28 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row28_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row29_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row29 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row29_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row30_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row30 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row30_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row31_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row31 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row31_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row32_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row32 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row32_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row39_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row39 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind1Row39_sub
end ProofLab.Erdos1011N41
