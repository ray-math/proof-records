import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1856 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1857 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1860 : Erdos1011Row := ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1862 : Erdos1011Row := ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1863 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1864 : Erdos1011Row := ⟨[(59, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1867 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1869 : Erdos1011Row := ⟨[(8, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1870 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1871 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1873 : Erdos1011Row := ⟨[(39, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1874 : Erdos1011Row := ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk87 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1856,n41SharedS10A6L5StarR127J101T2Kind0Row1857,n41SharedS10A6L5StarR127J101T2Kind0Row1860,n41SharedS10A6L5StarR127J101T2Kind0Row1862,n41SharedS10A6L5StarR127J101T2Kind0Row1863,n41SharedS10A6L5StarR127J101T2Kind0Row1864,n41SharedS10A6L5StarR127J101T2Kind0Row1867,n41SharedS10A6L5StarR127J101T2Kind0Row1869,n41SharedS10A6L5StarR127J101T2Kind0Row1870,n41SharedS10A6L5StarR127J101T2Kind0Row1871,n41SharedS10A6L5StarR127J101T2Kind0Row1873,n41SharedS10A6L5StarR127J101T2Kind0Row1874]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk87_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk87 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1856, 1857, 1860, 1862, 1863, 1864, 1867, 1869, 1870, 1871, 1873, 1874] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk87, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk87_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1856_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1856 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1856_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1857_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1857 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1857_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1860_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1860 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1860_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1862_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1862 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1862_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1863_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1863 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1863_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1864_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1864 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1864_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1867_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1867 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1867_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1869_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1869 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1869_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1870_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1870 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1870_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1871_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1871 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1871_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1873_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1873 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1873_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1874_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1874 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1874_sub
end ProofLab.Erdos1011N41
