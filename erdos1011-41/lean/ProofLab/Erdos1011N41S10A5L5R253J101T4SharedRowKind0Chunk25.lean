import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1013 : Erdos1011Row := ⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1018 : Erdos1011Row := ⟨[(7, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1019 : Erdos1011Row := ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1021 : Erdos1011Row := ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1023 : Erdos1011Row := ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1028 : Erdos1011Row := ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1032 : Erdos1011Row := ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1034 : Erdos1011Row := ⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1040 : Erdos1011Row := ⟨[(27, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1043 : Erdos1011Row := ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1045 : Erdos1011Row := ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1054 : Erdos1011Row := ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1013,n41SharedS10A5L5R253J101T4Kind0Row1018,n41SharedS10A5L5R253J101T4Kind0Row1019,n41SharedS10A5L5R253J101T4Kind0Row1021,n41SharedS10A5L5R253J101T4Kind0Row1023,n41SharedS10A5L5R253J101T4Kind0Row1028,n41SharedS10A5L5R253J101T4Kind0Row1032,n41SharedS10A5L5R253J101T4Kind0Row1034,n41SharedS10A5L5R253J101T4Kind0Row1040,n41SharedS10A5L5R253J101T4Kind0Row1043,n41SharedS10A5L5R253J101T4Kind0Row1045,n41SharedS10A5L5R253J101T4Kind0Row1054]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk25_eq : n41SharedS10A5L5R253J101T4Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1013, 1018, 1019, 1021, 1023, 1028, 1032, 1034, 1040, 1043, 1045, 1054] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk25, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1013_sub : n41SharedS10A5L5R253J101T4Kind0Row1013 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1013_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1018_sub : n41SharedS10A5L5R253J101T4Kind0Row1018 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1018_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1019_sub : n41SharedS10A5L5R253J101T4Kind0Row1019 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1019_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1021_sub : n41SharedS10A5L5R253J101T4Kind0Row1021 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1021_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1023_sub : n41SharedS10A5L5R253J101T4Kind0Row1023 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1023_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1028_sub : n41SharedS10A5L5R253J101T4Kind0Row1028 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1028_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1032_sub : n41SharedS10A5L5R253J101T4Kind0Row1032 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1032_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1034_sub : n41SharedS10A5L5R253J101T4Kind0Row1034 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1034_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1040_sub : n41SharedS10A5L5R253J101T4Kind0Row1040 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1040_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1043_sub : n41SharedS10A5L5R253J101T4Kind0Row1043 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1043_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1045_sub : n41SharedS10A5L5R253J101T4Kind0Row1045 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1045_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1054_sub : n41SharedS10A5L5R253J101T4Kind0Row1054 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1054_sub
end ProofLab.Erdos1011N41
