import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1012 : Erdos1011Row := ⟨[(67, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1013 : Erdos1011Row := ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1014 : Erdos1011Row := ⟨[(78, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1018 : Erdos1011Row := ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1019 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1021 : Erdos1011Row := ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1022 : Erdos1011Row := ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1023 : Erdos1011Row := ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1024 : Erdos1011Row := ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1025 : Erdos1011Row := ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1027 : Erdos1011Row := ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1028 : Erdos1011Row := ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1012,n41SharedS10A5L5R253J101T3Kind0Row1013,n41SharedS10A5L5R253J101T3Kind0Row1014,n41SharedS10A5L5R253J101T3Kind0Row1018,n41SharedS10A5L5R253J101T3Kind0Row1019,n41SharedS10A5L5R253J101T3Kind0Row1021,n41SharedS10A5L5R253J101T3Kind0Row1022,n41SharedS10A5L5R253J101T3Kind0Row1023,n41SharedS10A5L5R253J101T3Kind0Row1024,n41SharedS10A5L5R253J101T3Kind0Row1025,n41SharedS10A5L5R253J101T3Kind0Row1027,n41SharedS10A5L5R253J101T3Kind0Row1028]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk33_eq : n41SharedS10A5L5R253J101T3Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1012, 1013, 1014, 1018, 1019, 1021, 1022, 1023, 1024, 1025, 1027, 1028] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk33, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1012_sub : n41SharedS10A5L5R253J101T3Kind0Row1012 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1012_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1013_sub : n41SharedS10A5L5R253J101T3Kind0Row1013 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1013_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1014_sub : n41SharedS10A5L5R253J101T3Kind0Row1014 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1014_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1018_sub : n41SharedS10A5L5R253J101T3Kind0Row1018 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1018_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1019_sub : n41SharedS10A5L5R253J101T3Kind0Row1019 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1019_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1021_sub : n41SharedS10A5L5R253J101T3Kind0Row1021 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1021_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1022_sub : n41SharedS10A5L5R253J101T3Kind0Row1022 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1022_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1023_sub : n41SharedS10A5L5R253J101T3Kind0Row1023 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1023_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1024_sub : n41SharedS10A5L5R253J101T3Kind0Row1024 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1024_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1025_sub : n41SharedS10A5L5R253J101T3Kind0Row1025 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1025_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1027_sub : n41SharedS10A5L5R253J101T3Kind0Row1027 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1027_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1028_sub : n41SharedS10A5L5R253J101T3Kind0Row1028 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1028_sub
end ProofLab.Erdos1011N41
