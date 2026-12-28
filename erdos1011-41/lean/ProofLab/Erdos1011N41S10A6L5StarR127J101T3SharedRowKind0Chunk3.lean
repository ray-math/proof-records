import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row83 : Erdos1011Row := ⟨[(27, (1 : Int)), (29, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row84 : Erdos1011Row := ⟨[(28, (1 : Int)), (29, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row85 : Erdos1011Row := ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row86 : Erdos1011Row := ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row87 : Erdos1011Row := ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row88 : Erdos1011Row := ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row91 : Erdos1011Row := ⟨[(35, (1 : Int)), (37, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row92 : Erdos1011Row := ⟨[(35, (1 : Int)), (38, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row94 : Erdos1011Row := ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row95 : Erdos1011Row := ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row83,n41SharedS10A6L5StarR127J101T3Kind0Row84,n41SharedS10A6L5StarR127J101T3Kind0Row85,n41SharedS10A6L5StarR127J101T3Kind0Row86,n41SharedS10A6L5StarR127J101T3Kind0Row87,n41SharedS10A6L5StarR127J101T3Kind0Row88,n41SharedS10A6L5StarR127J101T3Kind0Row91,n41SharedS10A6L5StarR127J101T3Kind0Row92,n41SharedS10A6L5StarR127J101T3Kind0Row93,n41SharedS10A6L5StarR127J101T3Kind0Row94,n41SharedS10A6L5StarR127J101T3Kind0Row95,n41SharedS10A6L5StarR127J101T3Kind0Row96]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk3_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk3, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row83_sub : n41SharedS10A6L5StarR127J101T3Kind0Row83 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row83_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row84_sub : n41SharedS10A6L5StarR127J101T3Kind0Row84 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row84_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row85_sub : n41SharedS10A6L5StarR127J101T3Kind0Row85 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row85_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row86_sub : n41SharedS10A6L5StarR127J101T3Kind0Row86 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row86_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row87_sub : n41SharedS10A6L5StarR127J101T3Kind0Row87 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row87_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row88_sub : n41SharedS10A6L5StarR127J101T3Kind0Row88 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row88_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row91_sub : n41SharedS10A6L5StarR127J101T3Kind0Row91 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row91_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row92_sub : n41SharedS10A6L5StarR127J101T3Kind0Row92 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row92_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row93_sub : n41SharedS10A6L5StarR127J101T3Kind0Row93 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row93_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row94_sub : n41SharedS10A6L5StarR127J101T3Kind0Row94 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row94_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row95_sub : n41SharedS10A6L5StarR127J101T3Kind0Row95 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row95_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row96_sub : n41SharedS10A6L5StarR127J101T3Kind0Row96 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row96_sub
end ProofLab.Erdos1011N41
