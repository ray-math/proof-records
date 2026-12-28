import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row842 : Erdos1011Row := ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row843 : Erdos1011Row := ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row844 : Erdos1011Row := ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row847 : Erdos1011Row := ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row848 : Erdos1011Row := ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row850 : Erdos1011Row := ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row851 : Erdos1011Row := ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row854 : Erdos1011Row := ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row856 : Erdos1011Row := ⟨[(7, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row857 : Erdos1011Row := ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row858 : Erdos1011Row := ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row859 : Erdos1011Row := ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk32 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row842,n41SharedS10A6L5StarR127J101T2Kind0Row843,n41SharedS10A6L5StarR127J101T2Kind0Row844,n41SharedS10A6L5StarR127J101T2Kind0Row847,n41SharedS10A6L5StarR127J101T2Kind0Row848,n41SharedS10A6L5StarR127J101T2Kind0Row850,n41SharedS10A6L5StarR127J101T2Kind0Row851,n41SharedS10A6L5StarR127J101T2Kind0Row854,n41SharedS10A6L5StarR127J101T2Kind0Row856,n41SharedS10A6L5StarR127J101T2Kind0Row857,n41SharedS10A6L5StarR127J101T2Kind0Row858,n41SharedS10A6L5StarR127J101T2Kind0Row859]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk32_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [842, 843, 844, 847, 848, 850, 851, 854, 856, 857, 858, 859] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk32, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk32_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row842_sub : n41SharedS10A6L5StarR127J101T2Kind0Row842 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row842_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row843_sub : n41SharedS10A6L5StarR127J101T2Kind0Row843 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row843_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row844_sub : n41SharedS10A6L5StarR127J101T2Kind0Row844 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row844_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row847_sub : n41SharedS10A6L5StarR127J101T2Kind0Row847 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row847_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row848_sub : n41SharedS10A6L5StarR127J101T2Kind0Row848 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row848_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row850_sub : n41SharedS10A6L5StarR127J101T2Kind0Row850 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row850_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row851_sub : n41SharedS10A6L5StarR127J101T2Kind0Row851 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row851_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row854_sub : n41SharedS10A6L5StarR127J101T2Kind0Row854 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row854_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row856_sub : n41SharedS10A6L5StarR127J101T2Kind0Row856 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row856_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row857_sub : n41SharedS10A6L5StarR127J101T2Kind0Row857 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row857_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row858_sub : n41SharedS10A6L5StarR127J101T2Kind0Row858 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row858_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row859_sub : n41SharedS10A6L5StarR127J101T2Kind0Row859 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row859_sub
end ProofLab.Erdos1011N41
