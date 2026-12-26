import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range507Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range507Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 4, 4, 44⟩,
  ⟨507, 2, 4, 2, 44⟩,
  ⟨507, 8, 4, 2, 44⟩,
  ⟨507, 9, 4, 4, 70⟩,
  ⟨507, 10, 4, 4, 70⟩,
  ⟨507, 16, 4, 4, 44⟩,
  ⟨507, 17, 4, 6, 70⟩,
  ⟨507, 18, 4, 4, 70⟩,
  ⟨507, 32, 4, 4, 44⟩,
  ⟨507, 33, 4, 6, 70⟩,
  ⟨507, 34, 4, 4, 70⟩,
  ⟨507, 40, 4, 4, 70⟩,
  ⟨507, 41, 4, 6, 90⟩,
  ⟨507, 42, 4, 6, 90⟩,
  ⟨507, 64, 4, 4, 44⟩,
  ⟨507, 65, 4, 6, 70⟩,
  ⟨507, 66, 4, 4, 70⟩,
  ⟨507, 72, 4, 4, 70⟩,
  ⟨507, 73, 4, 6, 90⟩,
  ⟨507, 74, 4, 6, 90⟩,
  ⟨507, 80, 4, 6, 70⟩,
  ⟨507, 81, 3, 8, 90⟩,
  ⟨507, 82, 4, 6, 90⟩,
  ⟨507, 128, 4, 4, 44⟩,
  ⟨507, 129, 4, 6, 70⟩,
  ⟨507, 130, 4, 4, 70⟩,
  ⟨507, 136, 4, 4, 70⟩,
  ⟨507, 137, 4, 6, 90⟩,
  ⟨507, 138, 4, 6, 90⟩,
  ⟨507, 144, 4, 6, 70⟩,
  ⟨507, 145, 3, 8, 90⟩,
  ⟨507, 146, 4, 6, 90⟩,
  ⟨507, 160, 4, 6, 70⟩,
  ⟨507, 161, 4, 8, 90⟩,
  ⟨507, 162, 4, 6, 90⟩,
  ⟨507, 168, 4, 6, 90⟩,
  ⟨507, 169, 3, 8, 102⟩,
  ⟨507, 170, 4, 8, 104⟩,
  ⟨507, 256, 4, 4, 44⟩,
  ⟨507, 258, 4, 4, 70⟩,
  ⟨507, 264, 4, 4, 70⟩,
  ⟨507, 266, 4, 6, 90⟩,
  ⟨507, 272, 4, 6, 70⟩,
  ⟨507, 274, 4, 6, 90⟩,
  ⟨507, 288, 4, 6, 70⟩,
  ⟨507, 290, 4, 6, 90⟩,
  ⟨507, 296, 4, 6, 90⟩,
  ⟨507, 298, 4, 8, 104⟩,
  ⟨507, 320, 4, 6, 70⟩,
  ⟨507, 322, 4, 6, 90⟩,
  ⟨507, 328, 4, 6, 90⟩,
  ⟨507, 330, 4, 8, 104⟩,
  ⟨507, 336, 4, 8, 90⟩,
  ⟨507, 338, 3, 8, 102⟩]

theorem erdos1011PriceS10A4L9Range507Keys : erdos1011PriceS10A4L9Range507Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range507Domain 507 1 := by decide +kernel

theorem erdos1011PriceS10A4L9Range507Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range507Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range507 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range507Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range507Keys erdos1011PriceS10A4L9Range507Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range507
