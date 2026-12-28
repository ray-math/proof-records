import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind1Row175 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row195 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row197 : Erdos1011Row := ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row206 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row208 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row217 : Erdos1011Row := ⟨[(1870, (1 : Int)), (846, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row219 : Erdos1011Row := ⟨[(1878, (1 : Int)), (854, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row239 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row241 : Erdos1011Row := ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row250 : Erdos1011Row := ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row252 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind1Row261 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind1Row175,n41SharedS10A7L5EdgeR127J101T3Kind1Row195,n41SharedS10A7L5EdgeR127J101T3Kind1Row197,n41SharedS10A7L5EdgeR127J101T3Kind1Row206,n41SharedS10A7L5EdgeR127J101T3Kind1Row208,n41SharedS10A7L5EdgeR127J101T3Kind1Row217,n41SharedS10A7L5EdgeR127J101T3Kind1Row219,n41SharedS10A7L5EdgeR127J101T3Kind1Row239,n41SharedS10A7L5EdgeR127J101T3Kind1Row241,n41SharedS10A7L5EdgeR127J101T3Kind1Row250,n41SharedS10A7L5EdgeR127J101T3Kind1Row252,n41SharedS10A7L5EdgeR127J101T3Kind1Row261]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_eq : n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 7) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 7 127)) [175, 195, 197, 206, 208, 217, 219, 239, 241, 250, 252, 261] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row175_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row175 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row175_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row195_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row195 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row195_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row197_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row197 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row197_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row206_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row206 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row206_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row208_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row208 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row208_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row217_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row217 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row217_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row219_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row219 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row219_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row239_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row239 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row239_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row241_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row241 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row241_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row250_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row250 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row250_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row252_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row252 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row252_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind1Row261_sub : n41SharedS10A7L5EdgeR127J101T3Kind1Row261 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind1Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind1Row261_sub
end ProofLab.Erdos1011N41
