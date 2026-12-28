import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row82 : Erdos1011Row := ⟨[(1902, (1 : Int)), (878, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row83 : Erdos1011Row := ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row84 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row85 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row86 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row87 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row88 : Erdos1011Row := ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row89 : Erdos1011Row := ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row90 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row91 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row92 : Erdos1011Row := ⟨[(2022, (1 : Int)), (998, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind1Row93 : Erdos1011Row := ⟨[(2028, (1 : Int)), (1004, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind1Row82,n41SharedConditionalS10A5L7R1013J405T2Kind1Row83,n41SharedConditionalS10A5L7R1013J405T2Kind1Row84,n41SharedConditionalS10A5L7R1013J405T2Kind1Row85,n41SharedConditionalS10A5L7R1013J405T2Kind1Row86,n41SharedConditionalS10A5L7R1013J405T2Kind1Row87,n41SharedConditionalS10A5L7R1013J405T2Kind1Row88,n41SharedConditionalS10A5L7R1013J405T2Kind1Row89,n41SharedConditionalS10A5L7R1013J405T2Kind1Row90,n41SharedConditionalS10A5L7R1013J405T2Kind1Row91,n41SharedConditionalS10A5L7R1013J405T2Kind1Row92,n41SharedConditionalS10A5L7R1013J405T2Kind1Row93]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_eq : n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 7 1013 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 1013)) [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row82_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row82 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row82_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row83_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row83 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row83_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row84_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row84 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row84_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row85_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row85 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row85_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row86_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row86 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row86_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row87_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row87 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row87_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row88_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row88 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row88_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row89_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row89 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row89_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row90_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row90 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row90_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row91_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row91 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row91_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row92_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row92 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row92_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind1Row93_sub : n41SharedConditionalS10A5L7R1013J405T2Kind1Row93 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind1Row93_sub
end ProofLab.Erdos1011N41
