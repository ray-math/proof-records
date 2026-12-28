import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1964 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1967 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1969 : Erdos1011Row := ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1970 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1971 : Erdos1011Row := ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1974 : Erdos1011Row := ⟨[(78, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1975 : Erdos1011Row := ⟨[(79, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1979 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1982 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1985 : Erdos1011Row := ⟨[(78, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1986 : Erdos1011Row := ⟨[(79, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1989 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1964,n41SharedConditionalS10A5L5R509J229T2Kind0Row1967,n41SharedConditionalS10A5L5R509J229T2Kind0Row1969,n41SharedConditionalS10A5L5R509J229T2Kind0Row1970,n41SharedConditionalS10A5L5R509J229T2Kind0Row1971,n41SharedConditionalS10A5L5R509J229T2Kind0Row1974,n41SharedConditionalS10A5L5R509J229T2Kind0Row1975,n41SharedConditionalS10A5L5R509J229T2Kind0Row1979,n41SharedConditionalS10A5L5R509J229T2Kind0Row1982,n41SharedConditionalS10A5L5R509J229T2Kind0Row1985,n41SharedConditionalS10A5L5R509J229T2Kind0Row1986,n41SharedConditionalS10A5L5R509J229T2Kind0Row1989]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1964, 1967, 1969, 1970, 1971, 1974, 1975, 1979, 1982, 1985, 1986, 1989] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1964_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1964 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1964_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1967_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1967 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1967_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1969_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1969 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1969_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1970_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1970 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1970_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1971_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1971 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1971_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1974_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1974 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1974_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1975_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1975 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1975_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1979_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1979 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1979_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1982_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1982 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1982_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1985_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1985 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1985_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1986_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1986 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1986_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1989_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1989 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1989_sub
end ProofLab.Erdos1011N41
