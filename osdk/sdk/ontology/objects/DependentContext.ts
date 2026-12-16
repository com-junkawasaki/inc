import type { PropertyDef as $PropertyDef } from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';
import type { $ExpectedClientVersion } from '../../OntologyMetadata.js';
import type { LeanProofArtifact } from './LeanProofArtifact.js';
import type { TranslationPreservation } from './TranslationPreservation.js';
import type {
  PropertyKeys as $PropertyKeys,
  ObjectTypeDefinition as $ObjectTypeDefinition,
  ObjectMetadata as $ObjectMetadata,
} from '@osdk/client';
import type {
  ObjectSet as $ObjectSet,
  Osdk as $Osdk,
  OsdkObject as $OsdkObject,
  PropertyValueWireToClient as $PropType,
  SingleLinkAccessor as $SingleLinkAccessor,
} from '@osdk/client';

export namespace DependentContext {
  export type PropertyKeys =
    | 'canonicalTargetId'
    | 'contextId'
    | 'contextName'
    | 'createdAt'
    | 'creationDate'
    | 'egressPermitted'
    | 'executionMode'
    | 'governanceStatus'
    | 'hasTargetInvariance'
    | 'isCoherent'
    | 'ontologyVerificationState'
    | 'presheafCount'
    | 'repositoryAnchorId'
    | 'translationId'
    | 'updatedAt'
    | 'validationDigest';

  export interface Links {
    readonly containedArtifacts: LeanProofArtifact.ObjectSet;
    readonly sourceTranslations: $SingleLinkAccessor<TranslationPreservation>;
  }

  export interface Props {
    /**
     *   property status: active
     *
     *   display name: 'CanonicalTargetId'
     */
    readonly canonicalTargetId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ContextId'
     */
    readonly contextId: $PropType['string'];
    /**
     *   property status: active
     *
     *   display name: 'ContextName'
     */
    readonly contextName: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'CreatedAt'
     */
    readonly createdAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'CreationDate'
     */
    readonly creationDate: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'EgressPermitted'
     */
    readonly egressPermitted: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ExecutionMode'
     */
    readonly executionMode: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'GovernanceStatus'
     */
    readonly governanceStatus: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'HasTargetInvariance'
     */
    readonly hasTargetInvariance: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'IsCoherent'
     */
    readonly isCoherent: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'OntologyVerificationState'
     */
    readonly ontologyVerificationState: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'PresheafCount'
     */
    readonly presheafCount: $PropType['integer'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'RepositoryAnchorId'
     */
    readonly repositoryAnchorId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'TranslationId'
     */
    readonly translationId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'UpdatedAt'
     */
    readonly updatedAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ValidationDigest'
     */
    readonly validationDigest: $PropType['string'] | undefined;
  }
  export type StrictProps = Props;

  export interface ObjectSet extends $ObjectSet<DependentContext, DependentContext.ObjectSet> {}

  export type OsdkInstance<
    OPTIONS extends never | '$rid' = never,
    K extends keyof DependentContext.Props = keyof DependentContext.Props,
  > = $Osdk.Instance<DependentContext, OPTIONS, K>;

  /** @deprecated use OsdkInstance */
  export type OsdkObject<
    OPTIONS extends never | '$rid' = never,
    K extends keyof DependentContext.Props = keyof DependentContext.Props,
  > = OsdkInstance<OPTIONS, K>;
}

export interface DependentContext extends $ObjectTypeDefinition {
  osdkMetadata: typeof $osdkMetadata;
  type: 'object';
  apiName: 'DependentContext';
  primaryKeyApiName: 'contextId';
  primaryKeyType: 'string';
  __DefinitionMetadata?: {
    objectSet: DependentContext.ObjectSet;
    props: DependentContext.Props;
    linksType: DependentContext.Links;
    strictProps: DependentContext.StrictProps;
    requiredProps: 'contextId';
    apiName: 'DependentContext';
    description: 'A dependent type-theoretic context used in the scoped syntax and semantic substitution constructions.';
    displayName: 'Dependent Context';
    icon: {
      type: 'blueprint';
      color: '#2D72D2';
      name: 'cube';
    };
    implements: [];
    interfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    inverseInterfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    links: {
      containedArtifacts: $ObjectMetadata.Link<LeanProofArtifact, true>;
      sourceTranslations: $ObjectMetadata.Link<TranslationPreservation, false>;
    };
    pluralDisplayName: '';
    primaryKeyApiName: 'contextId';
    primaryKeyType: 'string';
    properties: {
      /**
       *   property status: active
       *
       *   display name: 'CanonicalTargetId'
       */
      canonicalTargetId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ContextId'
       */
      contextId: $PropertyDef<'string', 'non-nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ContextName'
       */
      contextName: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'CreatedAt'
       */
      createdAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'CreationDate'
       */
      creationDate: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'EgressPermitted'
       */
      egressPermitted: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ExecutionMode'
       */
      executionMode: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'GovernanceStatus'
       */
      governanceStatus: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'HasTargetInvariance'
       */
      hasTargetInvariance: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'IsCoherent'
       */
      isCoherent: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'OntologyVerificationState'
       */
      ontologyVerificationState: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'PresheafCount'
       */
      presheafCount: $PropertyDef<'integer', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'RepositoryAnchorId'
       */
      repositoryAnchorId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'TranslationId'
       */
      translationId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'UpdatedAt'
       */
      updatedAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ValidationDigest'
       */
      validationDigest: $PropertyDef<'string', 'nullable', 'single'>;
    };
    rid: 'ri.DependentContext';
    status: 'ACTIVE';
    titleProperty: 'contextId';
    type: 'object';
    visibility: undefined;
  };
}

export const DependentContext = {
  type: 'object',
  apiName: 'DependentContext',
  osdkMetadata: $osdkMetadata,
  primaryKeyApiName: 'contextId',
  primaryKeyType: 'string',
  internalDoNotUseMetadata: {
    rid: 'ri.DependentContext',
  },
} satisfies DependentContext & { internalDoNotUseMetadata: { rid: string } } as DependentContext;
