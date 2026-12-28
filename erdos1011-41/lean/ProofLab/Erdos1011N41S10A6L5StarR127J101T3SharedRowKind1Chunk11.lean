import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind1Row171 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row172 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row173 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row174 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row175 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row176 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row178 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row180 : Erdos1011Row := ⟨[(1768, (1 : Int)), (744, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row181 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row183 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row185 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind1Row186 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind1Row171,n41SharedS10A6L5StarR127J101T3Kind1Row172,n41SharedS10A6L5StarR127J101T3Kind1Row173,n41SharedS10A6L5StarR127J101T3Kind1Row174,n41SharedS10A6L5StarR127J101T3Kind1Row175,n41SharedS10A6L5StarR127J101T3Kind1Row176,n41SharedS10A6L5StarR127J101T3Kind1Row178,n41SharedS10A6L5StarR127J101T3Kind1Row180,n41SharedS10A6L5StarR127J101T3Kind1Row181,n41SharedS10A6L5StarR127J101T3Kind1Row183,n41SharedS10A6L5StarR127J101T3Kind1Row185,n41SharedS10A6L5StarR127J101T3Kind1Row186]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk11_eq : n41SharedS10A6L5StarR127J101T3Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [171, 172, 173, 174, 175, 176, 178, 180, 181, 183, 185, 186] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind1Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind1Row171_sub : n41SharedS10A6L5StarR127J101T3Kind1Row171 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row171_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row172_sub : n41SharedS10A6L5StarR127J101T3Kind1Row172 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row172_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row173_sub : n41SharedS10A6L5StarR127J101T3Kind1Row173 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row173_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row174_sub : n41SharedS10A6L5StarR127J101T3Kind1Row174 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row174_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row175_sub : n41SharedS10A6L5StarR127J101T3Kind1Row175 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row175_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row176_sub : n41SharedS10A6L5StarR127J101T3Kind1Row176 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row176_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row178_sub : n41SharedS10A6L5StarR127J101T3Kind1Row178 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row178_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row180_sub : n41SharedS10A6L5StarR127J101T3Kind1Row180 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row180_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row181_sub : n41SharedS10A6L5StarR127J101T3Kind1Row181 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row181_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row183_sub : n41SharedS10A6L5StarR127J101T3Kind1Row183 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row183_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row185_sub : n41SharedS10A6L5StarR127J101T3Kind1Row185 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row185_sub
theorem n41SharedS10A6L5StarR127J101T3Kind1Row186_sub : n41SharedS10A6L5StarR127J101T3Kind1Row186 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind1Row186_sub
end ProofLab.Erdos1011N41
