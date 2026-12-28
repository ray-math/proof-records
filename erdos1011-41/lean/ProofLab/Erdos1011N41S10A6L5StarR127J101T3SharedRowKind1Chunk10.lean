import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind1Row159 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row160 : Erdos1011Row := ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row161 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row162 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row163 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row164 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row165 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row166 : Erdos1011Row := ⟨[(1732, (1 : Int)), (708, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row167 : Erdos1011Row := ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row168 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row169 : Erdos1011Row := ⟨[(1736, (1 : Int)), (712, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row170 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind1Chunk10 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind1Row159,n41SharedS10A6L5StarR127J101T3Kind1Row160,n41SharedS10A6L5StarR127J101T3Kind1Row161,n41SharedS10A6L5StarR127J101T3Kind1Row162,n41SharedS10A6L5StarR127J101T3Kind1Row163,n41SharedS10A6L5StarR127J101T3Kind1Row164,n41SharedS10A6L5StarR127J101T3Kind1Row165,n41SharedS10A6L5StarR127J101T3Kind1Row166,n41SharedS10A6L5StarR127J101T3Kind1Row167,n41SharedS10A6L5StarR127J101T3Kind1Row168,n41SharedS10A6L5StarR127J101T3Kind1Row169,n41SharedS10A6L5StarR127J101T3Kind1Row170]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk10_eq : n41SharedS10A6L5StarR127J101T3Kind1Chunk10 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind1Chunk10, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind1Chunk10_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind1Row159_sub : n41SharedS10A6L5StarR127J101T3Kind1Row159 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row159_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row160_sub : n41SharedS10A6L5StarR127J101T3Kind1Row160 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row160_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row161_sub : n41SharedS10A6L5StarR127J101T3Kind1Row161 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row161_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row162_sub : n41SharedS10A6L5StarR127J101T3Kind1Row162 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row162_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row163_sub : n41SharedS10A6L5StarR127J101T3Kind1Row163 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row163_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row164_sub : n41SharedS10A6L5StarR127J101T3Kind1Row164 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row164_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row165_sub : n41SharedS10A6L5StarR127J101T3Kind1Row165 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row165_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row166_sub : n41SharedS10A6L5StarR127J101T3Kind1Row166 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row166_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row167_sub : n41SharedS10A6L5StarR127J101T3Kind1Row167 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row167_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row168_sub : n41SharedS10A6L5StarR127J101T3Kind1Row168 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row168_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row169_sub : n41SharedS10A6L5StarR127J101T3Kind1Row169 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row169_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row170_sub : n41SharedS10A6L5StarR127J101T3Kind1Row170 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row170_sub
end ProofLab.Erdos1011N41
