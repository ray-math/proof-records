import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind1Row222 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row223 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row224 : Erdos1011Row := ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row225 : Erdos1011Row := ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row226 : Erdos1011Row := ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row227 : Erdos1011Row := ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row228 : Erdos1011Row := ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row229 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row231 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row233 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row234 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row236 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind1Chunk14 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind1Row222,n41SharedS10A5L5R253J101T3Kind1Row223,n41SharedS10A5L5R253J101T3Kind1Row224,n41SharedS10A5L5R253J101T3Kind1Row225,n41SharedS10A5L5R253J101T3Kind1Row226,n41SharedS10A5L5R253J101T3Kind1Row227,n41SharedS10A5L5R253J101T3Kind1Row228,n41SharedS10A5L5R253J101T3Kind1Row229,n41SharedS10A5L5R253J101T3Kind1Row231,n41SharedS10A5L5R253J101T3Kind1Row233,n41SharedS10A5L5R253J101T3Kind1Row234,n41SharedS10A5L5R253J101T3Kind1Row236]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind1Chunk14_eq : n41SharedS10A5L5R253J101T3Kind1Chunk14 = erdos1011LPSelectRows (coverPreRows 10 5 253 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [222, 223, 224, 225, 226, 227, 228, 229, 231, 233, 234, 236] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind1Chunk14_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind1Chunk14, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind1Chunk14_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind1Row222_sub : n41SharedS10A5L5R253J101T3Kind1Row222 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind1Row222_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row223_sub : n41SharedS10A5L5R253J101T3Kind1Row223 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind1Row223_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row224_sub : n41SharedS10A5L5R253J101T3Kind1Row224 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row224_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row225_sub : n41SharedS10A5L5R253J101T3Kind1Row225 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row225_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row226_sub : n41SharedS10A5L5R253J101T3Kind1Row226 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row226_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row227_sub : n41SharedS10A5L5R253J101T3Kind1Row227 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row227_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row228_sub : n41SharedS10A5L5R253J101T3Kind1Row228 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row228_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row229_sub : n41SharedS10A5L5R253J101T3Kind1Row229 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row229_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row231_sub : n41SharedS10A5L5R253J101T3Kind1Row231 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row231_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row233_sub : n41SharedS10A5L5R253J101T3Kind1Row233 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row233_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row234_sub : n41SharedS10A5L5R253J101T3Kind1Row234 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row234_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row236_sub : n41SharedS10A5L5R253J101T3Kind1Row236 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row236_sub
end ProofLab.Erdos1011N41
