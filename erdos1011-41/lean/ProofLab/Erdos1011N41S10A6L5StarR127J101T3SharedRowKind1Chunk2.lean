import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind1Row33 : Erdos1011Row := ⟨[(1336, (1 : Int)), (312, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row34 : Erdos1011Row := ⟨[(1348, (1 : Int)), (324, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row35 : Erdos1011Row := ⟨[(1349, (1 : Int)), (325, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row36 : Erdos1011Row := ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row37 : Erdos1011Row := ⟨[(1352, (1 : Int)), (328, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row38 : Erdos1011Row := ⟨[(1353, (1 : Int)), (329, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row39 : Erdos1011Row := ⟨[(1356, (1 : Int)), (332, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row40 : Erdos1011Row := ⟨[(1357, (1 : Int)), (333, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row41 : Erdos1011Row := ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row42 : Erdos1011Row := ⟨[(1364, (1 : Int)), (340, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row43 : Erdos1011Row := ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row44 : Erdos1011Row := ⟨[(1368, (1 : Int)), (344, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind1Chunk2 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind1Row33,n41SharedS10A6L5StarR127J101T3Kind1Row34,n41SharedS10A6L5StarR127J101T3Kind1Row35,n41SharedS10A6L5StarR127J101T3Kind1Row36,n41SharedS10A6L5StarR127J101T3Kind1Row37,n41SharedS10A6L5StarR127J101T3Kind1Row38,n41SharedS10A6L5StarR127J101T3Kind1Row39,n41SharedS10A6L5StarR127J101T3Kind1Row40,n41SharedS10A6L5StarR127J101T3Kind1Row41,n41SharedS10A6L5StarR127J101T3Kind1Row42,n41SharedS10A6L5StarR127J101T3Kind1Row43,n41SharedS10A6L5StarR127J101T3Kind1Row44]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk2_eq : n41SharedS10A6L5StarR127J101T3Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind1Chunk2, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind1Chunk2_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind1Row33_sub : n41SharedS10A6L5StarR127J101T3Kind1Row33 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row33_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row34_sub : n41SharedS10A6L5StarR127J101T3Kind1Row34 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row34_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row35_sub : n41SharedS10A6L5StarR127J101T3Kind1Row35 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row35_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row36_sub : n41SharedS10A6L5StarR127J101T3Kind1Row36 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row36_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row37_sub : n41SharedS10A6L5StarR127J101T3Kind1Row37 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row37_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row38_sub : n41SharedS10A6L5StarR127J101T3Kind1Row38 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row38_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row39_sub : n41SharedS10A6L5StarR127J101T3Kind1Row39 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row39_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row40_sub : n41SharedS10A6L5StarR127J101T3Kind1Row40 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row40_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row41_sub : n41SharedS10A6L5StarR127J101T3Kind1Row41 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row41_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row42_sub : n41SharedS10A6L5StarR127J101T3Kind1Row42 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row42_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row43_sub : n41SharedS10A6L5StarR127J101T3Kind1Row43 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row43_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row44_sub : n41SharedS10A6L5StarR127J101T3Kind1Row44 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row44_sub
end ProofLab.Erdos1011N41
