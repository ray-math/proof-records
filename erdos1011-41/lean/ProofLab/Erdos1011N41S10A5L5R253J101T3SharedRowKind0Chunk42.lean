import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1189 : Erdos1011Row := ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1192 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1194 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1196 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1197 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1198 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1199 : Erdos1011Row := ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1200 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1202 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1203 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1205 : Erdos1011Row := ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1207 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1189,n41SharedS10A5L5R253J101T3Kind0Row1192,n41SharedS10A5L5R253J101T3Kind0Row1194,n41SharedS10A5L5R253J101T3Kind0Row1196,n41SharedS10A5L5R253J101T3Kind0Row1197,n41SharedS10A5L5R253J101T3Kind0Row1198,n41SharedS10A5L5R253J101T3Kind0Row1199,n41SharedS10A5L5R253J101T3Kind0Row1200,n41SharedS10A5L5R253J101T3Kind0Row1202,n41SharedS10A5L5R253J101T3Kind0Row1203,n41SharedS10A5L5R253J101T3Kind0Row1205,n41SharedS10A5L5R253J101T3Kind0Row1207]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk42_eq : n41SharedS10A5L5R253J101T3Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1189, 1192, 1194, 1196, 1197, 1198, 1199, 1200, 1202, 1203, 1205, 1207] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk42, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1189_sub : n41SharedS10A5L5R253J101T3Kind0Row1189 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1189_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1192_sub : n41SharedS10A5L5R253J101T3Kind0Row1192 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1192_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1194_sub : n41SharedS10A5L5R253J101T3Kind0Row1194 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1194_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1196_sub : n41SharedS10A5L5R253J101T3Kind0Row1196 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1196_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1197_sub : n41SharedS10A5L5R253J101T3Kind0Row1197 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1197_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1198_sub : n41SharedS10A5L5R253J101T3Kind0Row1198 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1198_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1199_sub : n41SharedS10A5L5R253J101T3Kind0Row1199 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1199_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1200_sub : n41SharedS10A5L5R253J101T3Kind0Row1200 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1200_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1202_sub : n41SharedS10A5L5R253J101T3Kind0Row1202 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1202_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1203_sub : n41SharedS10A5L5R253J101T3Kind0Row1203 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1203_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1205_sub : n41SharedS10A5L5R253J101T3Kind0Row1205 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1205_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1207_sub : n41SharedS10A5L5R253J101T3Kind0Row1207 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1207_sub
end ProofLab.Erdos1011N41
