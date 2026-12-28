import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row2120 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2124 : Erdos1011Row := ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2125 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2126 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2131 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2132 : Erdos1011Row := ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2133 : Erdos1011Row := ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2134 : Erdos1011Row := ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2135 : Erdos1011Row := ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2136 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2137 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row2143 : Erdos1011Row := ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk96 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row2120,n41SharedS10A5L5R127J101T3Kind0Row2124,n41SharedS10A5L5R127J101T3Kind0Row2125,n41SharedS10A5L5R127J101T3Kind0Row2126,n41SharedS10A5L5R127J101T3Kind0Row2131,n41SharedS10A5L5R127J101T3Kind0Row2132,n41SharedS10A5L5R127J101T3Kind0Row2133,n41SharedS10A5L5R127J101T3Kind0Row2134,n41SharedS10A5L5R127J101T3Kind0Row2135,n41SharedS10A5L5R127J101T3Kind0Row2136,n41SharedS10A5L5R127J101T3Kind0Row2137,n41SharedS10A5L5R127J101T3Kind0Row2143]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk96_eq : n41SharedS10A5L5R127J101T3Kind0Chunk96 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [2120, 2124, 2125, 2126, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2143] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk96_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk96, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk96_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row2120_sub : n41SharedS10A5L5R127J101T3Kind0Row2120 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2120_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2124_sub : n41SharedS10A5L5R127J101T3Kind0Row2124 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2124_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2125_sub : n41SharedS10A5L5R127J101T3Kind0Row2125 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2125_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2126_sub : n41SharedS10A5L5R127J101T3Kind0Row2126 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2126_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2131_sub : n41SharedS10A5L5R127J101T3Kind0Row2131 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2131_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2132_sub : n41SharedS10A5L5R127J101T3Kind0Row2132 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2132_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2133_sub : n41SharedS10A5L5R127J101T3Kind0Row2133 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2133_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2134_sub : n41SharedS10A5L5R127J101T3Kind0Row2134 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2134_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2135_sub : n41SharedS10A5L5R127J101T3Kind0Row2135 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2135_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2136_sub : n41SharedS10A5L5R127J101T3Kind0Row2136 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2136_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2137_sub : n41SharedS10A5L5R127J101T3Kind0Row2137 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2137_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row2143_sub : n41SharedS10A5L5R127J101T3Kind0Row2143 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row2143_sub
end ProofLab.Erdos1011N41
