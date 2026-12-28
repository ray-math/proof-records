import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1703 : Erdos1011Row := ⟨[(59, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1704 : Erdos1011Row := ⟨[(67, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1705 : Erdos1011Row := ⟨[(69, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1709 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1710 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1713 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1714 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1718 : Erdos1011Row := ⟨[(57, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1719 : Erdos1011Row := ⟨[(59, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1720 : Erdos1011Row := ⟨[(67, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1721 : Erdos1011Row := ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1723 : Erdos1011Row := ⟨[(852, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk74 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1703,n41SharedS10A6L5StarR127J101T3Kind0Row1704,n41SharedS10A6L5StarR127J101T3Kind0Row1705,n41SharedS10A6L5StarR127J101T3Kind0Row1709,n41SharedS10A6L5StarR127J101T3Kind0Row1710,n41SharedS10A6L5StarR127J101T3Kind0Row1713,n41SharedS10A6L5StarR127J101T3Kind0Row1714,n41SharedS10A6L5StarR127J101T3Kind0Row1718,n41SharedS10A6L5StarR127J101T3Kind0Row1719,n41SharedS10A6L5StarR127J101T3Kind0Row1720,n41SharedS10A6L5StarR127J101T3Kind0Row1721,n41SharedS10A6L5StarR127J101T3Kind0Row1723]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk74_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk74 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1703, 1704, 1705, 1709, 1710, 1713, 1714, 1718, 1719, 1720, 1721, 1723] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk74, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk74_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1703_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1703 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1703_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1704_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1704 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1704_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1705_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1705 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1705_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1709_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1709 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1709_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1710_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1710 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1710_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1713_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1713 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1713_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1714_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1714 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1714_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1718_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1718 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1718_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1719_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1719 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1719_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1720_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1720 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1720_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1721_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1721 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1721_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1723_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1723 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1723_sub
end ProofLab.Erdos1011N41
