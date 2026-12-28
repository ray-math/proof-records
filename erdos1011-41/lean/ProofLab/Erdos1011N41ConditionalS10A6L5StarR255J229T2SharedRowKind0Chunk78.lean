import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1994 : Erdos1011Row := ⟨[(46, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1995 : Erdos1011Row := ⟨[(48, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1996 : Erdos1011Row := ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1997 : Erdos1011Row := ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1998 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2003 : Erdos1011Row := ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2004 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2005 : Erdos1011Row := ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2006 : Erdos1011Row := ⟨[(48, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2007 : Erdos1011Row := ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2009 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2014 : Erdos1011Row := ⟨[(59, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1994,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1995,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1996,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1997,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1998,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2003,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2004,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2005,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2006,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2007,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2009,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1994, 1995, 1996, 1997, 1998, 2003, 2004, 2005, 2006, 2007, 2009, 2014] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1994_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1994 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1994_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1995_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1995 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1995_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1996_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1996 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1996_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1997_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1997 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1997_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1998_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1998 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1998_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2003_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2003 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2003_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2004_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2004 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2004_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2005_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2005 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2005_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2006_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2006 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2006_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2007_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2007 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2007_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2009_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2009 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2009_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2014_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2014 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2014_sub
end ProofLab.Erdos1011N41
