import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind1Row249 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row251 : Erdos1011Row := ⟨[(2021, (1 : Int)), (997, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row253 : Erdos1011Row := ⟨[(2024, (1 : Int)), (1000, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row254 : Erdos1011Row := ⟨[(2025, (1 : Int)), (1001, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row256 : Erdos1011Row := ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row258 : Erdos1011Row := ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row259 : Erdos1011Row := ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row260 : Erdos1011Row := ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row261 : Erdos1011Row := ⟨[(2052, (1 : Int)), (1028, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row262 : Erdos1011Row := ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row263 : Erdos1011Row := ⟨[(2054, (1 : Int)), (1030, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row264 : Erdos1011Row := ⟨[(2056, (1 : Int)), (1032, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind1Chunk17 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind1Row249,n41SharedS10A5L5R127J101T3Kind1Row251,n41SharedS10A5L5R127J101T3Kind1Row253,n41SharedS10A5L5R127J101T3Kind1Row254,n41SharedS10A5L5R127J101T3Kind1Row256,n41SharedS10A5L5R127J101T3Kind1Row258,n41SharedS10A5L5R127J101T3Kind1Row259,n41SharedS10A5L5R127J101T3Kind1Row260,n41SharedS10A5L5R127J101T3Kind1Row261,n41SharedS10A5L5R127J101T3Kind1Row262,n41SharedS10A5L5R127J101T3Kind1Row263,n41SharedS10A5L5R127J101T3Kind1Row264]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind1Chunk17_eq : n41SharedS10A5L5R127J101T3Kind1Chunk17 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [249, 251, 253, 254, 256, 258, 259, 260, 261, 262, 263, 264] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind1Chunk17_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind1Chunk17, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind1Chunk17_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind1Row249_sub : n41SharedS10A5L5R127J101T3Kind1Row249 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind1Row249_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row251_sub : n41SharedS10A5L5R127J101T3Kind1Row251 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind1Row251_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row253_sub : n41SharedS10A5L5R127J101T3Kind1Row253 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row253_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row254_sub : n41SharedS10A5L5R127J101T3Kind1Row254 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row254_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row256_sub : n41SharedS10A5L5R127J101T3Kind1Row256 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row256_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row258_sub : n41SharedS10A5L5R127J101T3Kind1Row258 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row258_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row259_sub : n41SharedS10A5L5R127J101T3Kind1Row259 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row259_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row260_sub : n41SharedS10A5L5R127J101T3Kind1Row260 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row260_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row261_sub : n41SharedS10A5L5R127J101T3Kind1Row261 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row261_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row262_sub : n41SharedS10A5L5R127J101T3Kind1Row262 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row262_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row263_sub : n41SharedS10A5L5R127J101T3Kind1Row263 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row263_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row264_sub : n41SharedS10A5L5R127J101T3Kind1Row264 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row264_sub
end ProofLab.Erdos1011N41
