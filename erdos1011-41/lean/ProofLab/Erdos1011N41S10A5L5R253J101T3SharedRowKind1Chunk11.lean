import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind1Row180 : Erdos1011Row := ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row181 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row182 : Erdos1011Row := ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row183 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row184 : Erdos1011Row := ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row185 : Erdos1011Row := ⟨[(1860, (1 : Int)), (836, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row186 : Erdos1011Row := ⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row187 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row188 : Erdos1011Row := ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row189 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row190 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind1Row192 : Erdos1011Row := ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind1Row180,n41SharedS10A5L5R253J101T3Kind1Row181,n41SharedS10A5L5R253J101T3Kind1Row182,n41SharedS10A5L5R253J101T3Kind1Row183,n41SharedS10A5L5R253J101T3Kind1Row184,n41SharedS10A5L5R253J101T3Kind1Row185,n41SharedS10A5L5R253J101T3Kind1Row186,n41SharedS10A5L5R253J101T3Kind1Row187,n41SharedS10A5L5R253J101T3Kind1Row188,n41SharedS10A5L5R253J101T3Kind1Row189,n41SharedS10A5L5R253J101T3Kind1Row190,n41SharedS10A5L5R253J101T3Kind1Row192]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind1Chunk11_eq : n41SharedS10A5L5R253J101T3Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 253 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 253)) [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 192] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind1Chunk11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind1Row180_sub : n41SharedS10A5L5R253J101T3Kind1Row180 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind1Row180_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row181_sub : n41SharedS10A5L5R253J101T3Kind1Row181 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind1Row181_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row182_sub : n41SharedS10A5L5R253J101T3Kind1Row182 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row182_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row183_sub : n41SharedS10A5L5R253J101T3Kind1Row183 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row183_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row184_sub : n41SharedS10A5L5R253J101T3Kind1Row184 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row184_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row185_sub : n41SharedS10A5L5R253J101T3Kind1Row185 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row185_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row186_sub : n41SharedS10A5L5R253J101T3Kind1Row186 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row186_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row187_sub : n41SharedS10A5L5R253J101T3Kind1Row187 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row187_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row188_sub : n41SharedS10A5L5R253J101T3Kind1Row188 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row188_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row189_sub : n41SharedS10A5L5R253J101T3Kind1Row189 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row189_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row190_sub : n41SharedS10A5L5R253J101T3Kind1Row190 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row190_sub
theorem n41SharedS10A5L5R253J101T3Kind1Row192_sub : n41SharedS10A5L5R253J101T3Kind1Row192 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind1Row192_sub
end ProofLab.Erdos1011N41
