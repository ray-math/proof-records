import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind1Row165 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row166 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row167 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row168 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row169 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row170 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row171 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row173 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row175 : Erdos1011Row := ⟨[(1768, (1 : Int)), (744, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row176 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row178 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind1Row182 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind1Row165,n41SharedS10A5L5R127J101T3Kind1Row166,n41SharedS10A5L5R127J101T3Kind1Row167,n41SharedS10A5L5R127J101T3Kind1Row168,n41SharedS10A5L5R127J101T3Kind1Row169,n41SharedS10A5L5R127J101T3Kind1Row170,n41SharedS10A5L5R127J101T3Kind1Row171,n41SharedS10A5L5R127J101T3Kind1Row173,n41SharedS10A5L5R127J101T3Kind1Row175,n41SharedS10A5L5R127J101T3Kind1Row176,n41SharedS10A5L5R127J101T3Kind1Row178,n41SharedS10A5L5R127J101T3Kind1Row182]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind1Chunk11_eq : n41SharedS10A5L5R127J101T3Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 127 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [165, 166, 167, 168, 169, 170, 171, 173, 175, 176, 178, 182] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind1Chunk11, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind1Row165_sub : n41SharedS10A5L5R127J101T3Kind1Row165 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind1Row165_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row166_sub : n41SharedS10A5L5R127J101T3Kind1Row166 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind1Row166_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row167_sub : n41SharedS10A5L5R127J101T3Kind1Row167 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row167_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row168_sub : n41SharedS10A5L5R127J101T3Kind1Row168 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row168_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row169_sub : n41SharedS10A5L5R127J101T3Kind1Row169 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row169_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row170_sub : n41SharedS10A5L5R127J101T3Kind1Row170 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row170_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row171_sub : n41SharedS10A5L5R127J101T3Kind1Row171 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row171_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row173_sub : n41SharedS10A5L5R127J101T3Kind1Row173 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row173_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row175_sub : n41SharedS10A5L5R127J101T3Kind1Row175 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row175_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row176_sub : n41SharedS10A5L5R127J101T3Kind1Row176 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row176_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row178_sub : n41SharedS10A5L5R127J101T3Kind1Row178 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row178_sub
theorem n41SharedS10A5L5R127J101T3Kind1Row182_sub : n41SharedS10A5L5R127J101T3Kind1Row182 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind1Row182_sub
end ProofLab.Erdos1011N41
