import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range403Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range403Table : List Erdos1011PriceWitness := [
  ⟨403, 1, 6, 6, 30⟩,
  ⟨403, 2, 6, 6, 30⟩,
  ⟨403, 16, 6, 4, 30⟩,
  ⟨403, 17, 6, 6, 50⟩,
  ⟨403, 18, 6, 6, 48⟩,
  ⟨403, 128, 6, 6, 30⟩,
  ⟨403, 129, 6, 6, 52⟩,
  ⟨403, 130, 6, 6, 50⟩,
  ⟨403, 144, 6, 6, 48⟩,
  ⟨403, 145, 4, 8, 60⟩,
  ⟨403, 146, 6, 6, 56⟩,
  ⟨403, 256, 6, 6, 30⟩,
  ⟨403, 258, 6, 6, 52⟩,
  ⟨403, 272, 6, 6, 50⟩,
  ⟨403, 274, 4, 8, 60⟩,
  ⟨404, 4, 8, 6, 30⟩,
  ⟨404, 16, 8, 6, 30⟩,
  ⟨404, 20, 6, 6, 46⟩,
  ⟨404, 128, 6, 8, 30⟩,
  ⟨404, 132, 6, 8, 44⟩,
  ⟨404, 144, 6, 6, 44⟩,
  ⟨404, 148, 6, 8, 46⟩,
  ⟨404, 256, 6, 8, 30⟩,
  ⟨404, 260, 6, 6, 44⟩,
  ⟨404, 272, 6, 8, 44⟩,
  ⟨404, 276, 6, 8, 46⟩,
  ⟨405, 1, 6, 6, 36⟩,
  ⟨405, 4, 6, 4, 34⟩,
  ⟨405, 5, 6, 6, 54⟩,
  ⟨405, 16, 6, 4, 36⟩,
  ⟨405, 17, 6, 6, 54⟩,
  ⟨405, 20, 6, 4, 54⟩,
  ⟨405, 21, 6, 6, 62⟩,
  ⟨405, 128, 6, 6, 36⟩,
  ⟨405, 129, 6, 6, 56⟩,
  ⟨405, 132, 6, 6, 54⟩,
  ⟨405, 133, 6, 6, 64⟩,
  ⟨405, 144, 6, 6, 54⟩,
  ⟨405, 145, 6, 6, 62⟩,
  ⟨405, 148, 6, 6, 60⟩,
  ⟨405, 149, 6, 8, 60⟩,
  ⟨405, 256, 6, 8, 34⟩,
  ⟨405, 260, 6, 6, 54⟩,
  ⟨405, 272, 4, 8, 54⟩,
  ⟨405, 276, 4, 8, 62⟩,
  ⟨406, 2, 6, 6, 32⟩,
  ⟨406, 4, 6, 6, 32⟩,
  ⟨406, 16, 6, 4, 32⟩,
  ⟨406, 18, 6, 6, 50⟩,
  ⟨406, 20, 6, 6, 52⟩,
  ⟨406, 128, 6, 6, 32⟩,
  ⟨406, 130, 4, 6, 50⟩,
  ⟨406, 132, 4, 6, 50⟩,
  ⟨406, 144, 4, 6, 50⟩,
  ⟨406, 146, 4, 6, 54⟩,
  ⟨406, 148, 4, 8, 56⟩,
  ⟨406, 256, 6, 6, 32⟩,
  ⟨406, 258, 6, 6, 54⟩,
  ⟨406, 260, 6, 6, 50⟩,
  ⟨406, 272, 6, 6, 50⟩,
  ⟨406, 274, 4, 6, 62⟩,
  ⟨406, 276, 4, 6, 60⟩]

theorem erdos1011PriceS9A4L9Range403Keys : erdos1011PriceS9A4L9Range403Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range403Domain 403 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range403Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range403Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range403 {R J : Nat}
    (hR : 403 ≤ R ∧ R < 407) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range403Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range403Keys erdos1011PriceS9A4L9Range403Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range403
