import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1232 : Erdos1011Row := ⟨[(69, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1236 : Erdos1011Row := ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1238 : Erdos1011Row := ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1239 : Erdos1011Row := ⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1244 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1247 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1249 : Erdos1011Row := ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1250 : Erdos1011Row := ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1252 : Erdos1011Row := ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1253 : Erdos1011Row := ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1256 : Erdos1011Row := ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1257 : Erdos1011Row := ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk53 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1232,n41SharedS10A5L5R127J101T3Kind0Row1236,n41SharedS10A5L5R127J101T3Kind0Row1238,n41SharedS10A5L5R127J101T3Kind0Row1239,n41SharedS10A5L5R127J101T3Kind0Row1244,n41SharedS10A5L5R127J101T3Kind0Row1247,n41SharedS10A5L5R127J101T3Kind0Row1249,n41SharedS10A5L5R127J101T3Kind0Row1250,n41SharedS10A5L5R127J101T3Kind0Row1252,n41SharedS10A5L5R127J101T3Kind0Row1253,n41SharedS10A5L5R127J101T3Kind0Row1256,n41SharedS10A5L5R127J101T3Kind0Row1257]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk53_eq : n41SharedS10A5L5R127J101T3Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1232, 1236, 1238, 1239, 1244, 1247, 1249, 1250, 1252, 1253, 1256, 1257] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk53_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk53, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk53_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1232_sub : n41SharedS10A5L5R127J101T3Kind0Row1232 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1232_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1236_sub : n41SharedS10A5L5R127J101T3Kind0Row1236 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1236_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1238_sub : n41SharedS10A5L5R127J101T3Kind0Row1238 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1238_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1239_sub : n41SharedS10A5L5R127J101T3Kind0Row1239 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1239_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1244_sub : n41SharedS10A5L5R127J101T3Kind0Row1244 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1244_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1247_sub : n41SharedS10A5L5R127J101T3Kind0Row1247 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1247_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1249_sub : n41SharedS10A5L5R127J101T3Kind0Row1249 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1249_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1250_sub : n41SharedS10A5L5R127J101T3Kind0Row1250 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1250_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1252_sub : n41SharedS10A5L5R127J101T3Kind0Row1252 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1252_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1253_sub : n41SharedS10A5L5R127J101T3Kind0Row1253 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1253_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1256_sub : n41SharedS10A5L5R127J101T3Kind0Row1256 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1256_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1257_sub : n41SharedS10A5L5R127J101T3Kind0Row1257 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1257_sub
end ProofLab.Erdos1011N41
