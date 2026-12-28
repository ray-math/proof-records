import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row640 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row642 : Erdos1011Row := ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row643 : Erdos1011Row := ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row644 : Erdos1011Row := ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row646 : Erdos1011Row := ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row647 : Erdos1011Row := ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row649 : Erdos1011Row := ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row650 : Erdos1011Row := ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row651 : Erdos1011Row := ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row655 : Erdos1011Row := ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row656 : Erdos1011Row := ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row657 : Erdos1011Row := ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk24 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row640,n41SharedS10A6L5StarR127J101T2Kind0Row642,n41SharedS10A6L5StarR127J101T2Kind0Row643,n41SharedS10A6L5StarR127J101T2Kind0Row644,n41SharedS10A6L5StarR127J101T2Kind0Row646,n41SharedS10A6L5StarR127J101T2Kind0Row647,n41SharedS10A6L5StarR127J101T2Kind0Row649,n41SharedS10A6L5StarR127J101T2Kind0Row650,n41SharedS10A6L5StarR127J101T2Kind0Row651,n41SharedS10A6L5StarR127J101T2Kind0Row655,n41SharedS10A6L5StarR127J101T2Kind0Row656,n41SharedS10A6L5StarR127J101T2Kind0Row657]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk24_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk24 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [640, 642, 643, 644, 646, 647, 649, 650, 651, 655, 656, 657] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk24, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk24_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row640_sub : n41SharedS10A6L5StarR127J101T2Kind0Row640 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row640_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row642_sub : n41SharedS10A6L5StarR127J101T2Kind0Row642 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row642_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row643_sub : n41SharedS10A6L5StarR127J101T2Kind0Row643 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row643_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row644_sub : n41SharedS10A6L5StarR127J101T2Kind0Row644 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row644_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row646_sub : n41SharedS10A6L5StarR127J101T2Kind0Row646 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row646_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row647_sub : n41SharedS10A6L5StarR127J101T2Kind0Row647 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row647_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row649_sub : n41SharedS10A6L5StarR127J101T2Kind0Row649 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row649_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row650_sub : n41SharedS10A6L5StarR127J101T2Kind0Row650 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row650_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row651_sub : n41SharedS10A6L5StarR127J101T2Kind0Row651 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row651_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row655_sub : n41SharedS10A6L5StarR127J101T2Kind0Row655 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row655_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row656_sub : n41SharedS10A6L5StarR127J101T2Kind0Row656 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row656_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row657_sub : n41SharedS10A6L5StarR127J101T2Kind0Row657 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row657_sub
end ProofLab.Erdos1011N41
