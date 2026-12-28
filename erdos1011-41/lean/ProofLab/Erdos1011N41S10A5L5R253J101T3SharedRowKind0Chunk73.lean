import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1893 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1894 : Erdos1011Row := ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1896 : Erdos1011Row := ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1897 : Erdos1011Row := ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1898 : Erdos1011Row := ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1899 : Erdos1011Row := ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1900 : Erdos1011Row := ⟨[(89, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1902 : Erdos1011Row := ⟨[(35, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1903 : Erdos1011Row := ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1908 : Erdos1011Row := ⟨[(59, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1910 : Erdos1011Row := ⟨[(69, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1916 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk73 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1893,n41SharedS10A5L5R253J101T3Kind0Row1894,n41SharedS10A5L5R253J101T3Kind0Row1896,n41SharedS10A5L5R253J101T3Kind0Row1897,n41SharedS10A5L5R253J101T3Kind0Row1898,n41SharedS10A5L5R253J101T3Kind0Row1899,n41SharedS10A5L5R253J101T3Kind0Row1900,n41SharedS10A5L5R253J101T3Kind0Row1902,n41SharedS10A5L5R253J101T3Kind0Row1903,n41SharedS10A5L5R253J101T3Kind0Row1908,n41SharedS10A5L5R253J101T3Kind0Row1910,n41SharedS10A5L5R253J101T3Kind0Row1916]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk73_eq : n41SharedS10A5L5R253J101T3Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1893, 1894, 1896, 1897, 1898, 1899, 1900, 1902, 1903, 1908, 1910, 1916] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk73_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk73, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk73_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1893_sub : n41SharedS10A5L5R253J101T3Kind0Row1893 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1893_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1894_sub : n41SharedS10A5L5R253J101T3Kind0Row1894 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1894_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1896_sub : n41SharedS10A5L5R253J101T3Kind0Row1896 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1896_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1897_sub : n41SharedS10A5L5R253J101T3Kind0Row1897 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1897_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1898_sub : n41SharedS10A5L5R253J101T3Kind0Row1898 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1898_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1899_sub : n41SharedS10A5L5R253J101T3Kind0Row1899 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1899_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1900_sub : n41SharedS10A5L5R253J101T3Kind0Row1900 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1900_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1902_sub : n41SharedS10A5L5R253J101T3Kind0Row1902 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1902_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1903_sub : n41SharedS10A5L5R253J101T3Kind0Row1903 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1903_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1908_sub : n41SharedS10A5L5R253J101T3Kind0Row1908 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1908_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1910_sub : n41SharedS10A5L5R253J101T3Kind0Row1910 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1910_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1916_sub : n41SharedS10A5L5R253J101T3Kind0Row1916 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1916_sub
end ProofLab.Erdos1011N41
