import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row974 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row977 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row978 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row981 : Erdos1011Row := ⟨[(46, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row982 : Erdos1011Row := ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row983 : Erdos1011Row := ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row984 : Erdos1011Row := ⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row985 : Erdos1011Row := ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row990 : Erdos1011Row := ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row991 : Erdos1011Row := ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row992 : Erdos1011Row := ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row993 : Erdos1011Row := ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk38 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row974,n41SharedS10A6L5StarR127J101T3Kind0Row977,n41SharedS10A6L5StarR127J101T3Kind0Row978,n41SharedS10A6L5StarR127J101T3Kind0Row981,n41SharedS10A6L5StarR127J101T3Kind0Row982,n41SharedS10A6L5StarR127J101T3Kind0Row983,n41SharedS10A6L5StarR127J101T3Kind0Row984,n41SharedS10A6L5StarR127J101T3Kind0Row985,n41SharedS10A6L5StarR127J101T3Kind0Row990,n41SharedS10A6L5StarR127J101T3Kind0Row991,n41SharedS10A6L5StarR127J101T3Kind0Row992,n41SharedS10A6L5StarR127J101T3Kind0Row993]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk38_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [974, 977, 978, 981, 982, 983, 984, 985, 990, 991, 992, 993] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk38, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk38_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row974_sub : n41SharedS10A6L5StarR127J101T3Kind0Row974 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row974_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row977_sub : n41SharedS10A6L5StarR127J101T3Kind0Row977 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row977_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row978_sub : n41SharedS10A6L5StarR127J101T3Kind0Row978 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row978_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row981_sub : n41SharedS10A6L5StarR127J101T3Kind0Row981 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row981_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row982_sub : n41SharedS10A6L5StarR127J101T3Kind0Row982 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row982_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row983_sub : n41SharedS10A6L5StarR127J101T3Kind0Row983 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row983_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row984_sub : n41SharedS10A6L5StarR127J101T3Kind0Row984 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row984_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row985_sub : n41SharedS10A6L5StarR127J101T3Kind0Row985 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row985_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row990_sub : n41SharedS10A6L5StarR127J101T3Kind0Row990 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row990_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row991_sub : n41SharedS10A6L5StarR127J101T3Kind0Row991 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row991_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row992_sub : n41SharedS10A6L5StarR127J101T3Kind0Row992 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row992_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row993_sub : n41SharedS10A6L5StarR127J101T3Kind0Row993 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row993_sub
end ProofLab.Erdos1011N41
